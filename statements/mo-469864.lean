import Mathlib

/-!
# Is invariant first-order logic with Hilbert's ε-operator captured by a first-order sentence?

Source: https://mathoverflow.net/questions/469864 (lo.logic; title: In finite model theory, is
invariant FOL with ε-operator unavoidably second-order?)
Credit: @happyc0der

## The source claim

> Throughout, all structures are finite.
>
> Say that a class of finite structures K is FOL_ε^inv-elementary iff it is the class of
> finite models of a sentence in the expansion of first-order logic by Hilbert's ε-operator
> which – on finite structures – do not depend on the choice of ε-operator used.
>
> Separately, for φ a first-order sentence in a language Σ, say that a class of structures K
> in a language Π (for simplicity disjoint from Σ) is FOL_φ^inv-elementary iff there is some
> Σ ⊔ Π-sentence θ such that the following are equivalent:
> M ∈ K. M has some expansion satisfying θ ∧ φ. Every expansion of M satisfying φ also
> satisfies θ.
>
> Is there some φ such that the FOL_φ^inv-elementary classes are exactly the
> FOL_ε^inv-elementary classes?

The asker adds that, for λ saying that < is a linear order of the domain, the question whether
FOL_ε^inv coincides with FOL_λ^inv (order-invariant first-order logic) is stated as an open
problem in Otto's paper on ε-logic (JSL 2000), and believes it is still open.

There are no answers. In the comments, one reader asks whether invariance lets ε be removed by
using universal quantifiers instead. The asker replies that it cannot (see Otto's paper):
expressions such as εφ = εψ add a layer of complexity, since on finite structures some such
coincidences are unavoidable and encode meaningful information, much as over finite structures
some order-invariant first-order sentences are not first-order expressible.

## What main asserts

main asserts the YES answer: there are a vocabulary `S` (playing Σ) and a first-order
`S`-sentence φ such that for every vocabulary `P` (playing Π) and every class `K` of finite
`P`-structures, `K` is FOL_φ^inv-elementary iff `K` is FOL_ε^inv-elementary. One φ has to
work for all vocabularies Π at once (the source asks for a single sentence capturing ε).
A disproof of main answers NO (no first-order sentence captures ε-invariant logic).
For orientation: plain first-order logic (φ = ⊤ over the empty vocabulary) is not a witness,
by Otto's theorem that ε-invariant logic is strictly more expressive than first-order logic
on finite structures; φ = λ is a witness iff Otto's open problem has a positive answer.

## Modelling choices

* Structures are carriers `M : Type` that are finite and nonempty: nonempty domains are the
  usual convention, and the ε-operator needs an element to pick. Vocabularies are Mathlib
  first-order languages `FirstOrder.Language.{0, 0}` (possibly infinite, which changes
  nothing since sentences are finite). A class of finite Π-structures is a predicate
  `FinClass P` on finite nonempty `P`-structures. Closure under isomorphism is not imposed,
  but each of the two notions below forces it, so for any other predicate both sides of the
  equivalence in main are false.
* ε-logic syntax (`EpsSyn`): first-order logic with the additional term construct ε x. ψ.
  Terms and formulas are defined simultaneously, as in Hilbert's ε-calculus, so ε x. ψ is a
  term for every ε-formula ψ (ε-terms may be nested, may contain parameters, and may occur
  wherever a term may occur). The primitives are variables, function symbols, ε, falsum,
  equality, relation symbols, implication and the universal quantifier; the other
  connectives and the existential quantifier are definable from these. Variables are
  `Fin n`; the binders ε and ∀ bind the last variable of their body, as in Mathlib.
* ε-logic semantics (`EpsSyn.denote`): the standard extensional semantics (Leisenring; the
  fixed-choice reading of Blass and Gurevich, as used for ε-invariance in finite model
  theory). An interpretation of ε on `M` is one choice function `c : Set M → M` on the power
  set, with `c X ∈ X` for every nonempty `X` and `c ∅` arbitrary (`IsChoice`), and the term
  ε x. ψ denotes `c` applied to the set of `x` satisfying ψ. Other conventions for the empty
  set (for instance reading it as `c` of the whole domain) give the same invariant classes,
  since ε x. ψ can be replaced by ε x. (ψ ∨ ∀ y. ¬ ψ(y)). The intensional reading, where the
  choice may also depend on the formula, is not used.
* `EpsInvariant ψ`: on every finite nonempty structure the truth value of the ε-sentence ψ is
  the same for all choice functions. `EpsInvElementary K`: some ε-invariant ψ has exactly the
  members of `K` as its finite models.
* `PhiInvElementary φ K` transcribes the source definition, the three conditions being
  equivalent for every finite nonempty `P`-structure `M`. An expansion of `M` is an
  `S`-structure on the same carrier; the expanded structure is Mathlib's `sumStructure` for
  the vocabulary `S.sum P`, whose symbols are the disjoint union of those of `S` and `P` (so
  Σ and Π are disjoint by construction). φ is read in `S.sum P` through `LHom.sumInl`, and θ
  is a first-order `S.sum P`-sentence. If any class is FOL_φ^inv-elementary at all, the
  three-way equivalence forces φ to have a model of every finite nonzero size.
* Function and constant symbols are allowed in `P` and `S`, not only relation symbols as is
  usual in finite model theory; this gives an equivalent question, since in both logics a
  function symbol can be traded for a relation symbol naming its graph. Likewise, symbols of
  `S` not occurring in φ add nothing, so quantifying over all vocabularies `S` is faithful.
-/

namespace OMA.S_mo_469864

open FirstOrder FirstOrder.Language

/-- The two syntactic categories of ε-logic. -/
inductive EpsKind
  | term
  | formula

/-- First-order logic with Hilbert's ε-operator over the vocabulary `L`:
`EpsSyn L .term n` are the ε-terms and `EpsSyn L .formula n` the ε-formulas whose free
variables are among the `n` variables `Fin n`. In `eps φ` (the term ε x. φ) and in `all φ`
(the formula ∀ x. φ) the bound variable is the last variable `Fin.last n` of the body `φ`. -/
inductive EpsSyn (L : FirstOrder.Language.{0, 0}) : EpsKind → ℕ → Type
  | var {n : ℕ} (i : Fin n) : EpsSyn L .term n
  | func {n l : ℕ} (f : L.Functions l) (ts : Fin l → EpsSyn L .term n) : EpsSyn L .term n
  | eps {n : ℕ} (φ : EpsSyn L .formula (n + 1)) : EpsSyn L .term n
  | falsum {n : ℕ} : EpsSyn L .formula n
  | equal {n : ℕ} (t₁ t₂ : EpsSyn L .term n) : EpsSyn L .formula n
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → EpsSyn L .term n) : EpsSyn L .formula n
  | imp {n : ℕ} (φ ψ : EpsSyn L .formula n) : EpsSyn L .formula n
  | all {n : ℕ} (φ : EpsSyn L .formula (n + 1)) : EpsSyn L .formula n

/-- Semantic values: a term denotes an element of `M`, a formula a proposition. -/
abbrev EpsKind.Val (M : Type) : EpsKind → Type
  | .term => M
  | .formula => Prop

/-- Value of an ε-term, or truth of an ε-formula, in the `L`-structure `M` under the variable
assignment `v`, when the ε-operator is interpreted by `c : Set M → M` (extensional semantics):
the term ε x. φ denotes `c` applied to the set of all `x` satisfying `φ`. -/
def EpsSyn.denote {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]
    (c : Set M → M) : {k : EpsKind} → {n : ℕ} → EpsSyn L k n → (Fin n → M) → k.Val M
  | _, _, .var i, v => v i
  | _, _, .func f ts, v => Structure.funMap (L := L) (M := M) f (fun i => (ts i).denote c v)
  | _, _, .eps φ, v => c {x | φ.denote c (Fin.snoc v x)}
  | _, _, .falsum, _ => False
  | _, _, .equal t₁ t₂, v => t₁.denote c v = t₂.denote c v
  | _, _, .rel R ts, v => Structure.RelMap (L := L) (M := M) R (fun i => (ts i).denote c v)
  | _, _, .imp φ ψ, v => φ.denote c v → ψ.denote c v
  | _, _, .all φ, v => ∀ x : M, φ.denote c (Fin.snoc v x)

/-- `c` interprets the ε-operator on `M`: it is a choice function on the power set of `M`,
picking an element of every nonempty subset (its value at the empty set is arbitrary). -/
def IsChoice {M : Type} (c : Set M → M) : Prop :=
  ∀ X : Set M, X.Nonempty → c X ∈ X

/-- ε-sentences: ε-formulas without free variables. -/
abbrev EpsSentence (L : FirstOrder.Language.{0, 0}) : Type :=
  EpsSyn L .formula 0

/-- Truth of the ε-sentence `ψ` in the `L`-structure `M` when ε is interpreted by `c`. -/
def EpsSentence.Realize {L : FirstOrder.Language.{0, 0}} (ψ : EpsSentence L) (M : Type)
    [L.Structure M] (c : Set M → M) : Prop :=
  EpsSyn.denote c ψ Fin.elim0

/-- The ε-sentence `ψ` is ε-invariant on finite structures: on every finite nonempty
`L`-structure its truth value does not depend on the choice function interpreting ε. -/
def EpsInvariant {L : FirstOrder.Language.{0, 0}} (ψ : EpsSentence L) : Prop :=
  ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M] (c₁ c₂ : Set M → M),
    IsChoice c₁ → IsChoice c₂ → (ψ.Realize M c₁ ↔ ψ.Realize M c₂)

/-- A class of finite (nonempty) `L`-structures, given as a predicate on them. -/
abbrev FinClass (L : FirstOrder.Language.{0, 0}) : Type 1 :=
  (M : Type) → [Finite M] → [Nonempty M] → [L.Structure M] → Prop

/-- FOL_ε^inv-elementary classes: `K` is the class of finite models of an ε-invariant
ε-sentence. -/
def EpsInvElementary {L : FirstOrder.Language.{0, 0}} (K : FinClass L) : Prop :=
  ∃ ψ : EpsSentence L, EpsInvariant ψ ∧
    ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M],
      (K M ↔ ∀ c : Set M → M, IsChoice c → ψ.Realize M c)

/-- Truth of the `S.sum P`-sentence `θ` in the expansion of the `P`-structure `iP` on `M` by
the `S`-structure `iS` on the same carrier. -/
def RealizeIn {S P : FirstOrder.Language.{0, 0}} {M : Type} (iS : S.Structure M)
    (iP : P.Structure M) (θ : (S.sum P).Sentence) : Prop :=
  @Sentence.Realize (S.sum P) M (@Language.sumStructure S P M iS iP) θ

/-- FOL_φ^inv-elementary classes: for the `S`-sentence `φ`, there is an `S.sum P`-sentence `θ`
such that for every finite nonempty `P`-structure `M` the following are equivalent:
`M` is in `K`; some expansion of `M` satisfies `θ ∧ φ`; every expansion of `M` satisfying `φ`
satisfies `θ`. -/
def PhiInvElementary {S P : FirstOrder.Language.{0, 0}} (φ : S.Sentence) (K : FinClass P) :
    Prop :=
  ∃ θ : (S.sum P).Sentence,
    ∀ (M : Type) [Finite M] [Nonempty M] [iP : P.Structure M],
      (K M ↔ ∃ iS : S.Structure M,
        RealizeIn iS iP θ ∧ RealizeIn iS iP ((LHom.sumInl : S →ᴸ S.sum P).onSentence φ)) ∧
      (K M ↔ ∀ iS : S.Structure M,
        RealizeIn iS iP ((LHom.sumInl : S →ᴸ S.sum P).onSentence φ) → RealizeIn iS iP θ)

/-- YES answer: some first-order sentence `φ` captures ε-invariant first-order logic, i.e. for
every vocabulary `P` the FOL_φ^inv-elementary classes of finite `P`-structures are exactly the
FOL_ε^inv-elementary ones. -/
theorem main : ∃ (S : FirstOrder.Language.{0, 0}) (φ : S.Sentence),
    ∀ (P : FirstOrder.Language.{0, 0}) (K : FinClass P),
      PhiInvElementary φ K ↔ EpsInvElementary K := by
  sorry

end OMA.S_mo_469864

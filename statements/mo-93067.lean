import Mathlib

/-!
# A least model contains a given model and a given set

Source: https://mathoverflow.net/questions/93067
Credit: @happyc0der

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The source (Song Li, MathOverflow question 93067, 2012)

I have known that for a transitive model of ZFC, M, x is a M-generic filter of some forcing
notion in M, then M[x] is least transitive model of ZFC which contains M and {x}. M[x] is just
the set of all values of names in M. My question is, if I replace 'a M-generic filter of some
forcing notion in M' by an arbitrary subset of some element of M, how to define such a least
model? i.e. M is a transitive model of ZFC, x is a set and x is a subset of some element of M.
Can we define a least transitive model M[x] of ZFC such that M ⊂ M[x] and x ∈ M[x]?

## The thread

The question has no answers, but its comments, through a linked question, settle it for set
models.

* Ed Dean links MathOverflow question 83298, the same question for any set `x`. Its accepted
  answer (J. D. Hamkins) shows that it is consistent with ZFC that no transitive model of ZFC
  contains `M` and `x` at all: take `M` countable and `x` a real coding a well-order of `ω` of
  the order type of the height of `M`. Every model of ZFC containing `x` is then strictly taller
  than `M`, while inside the second level `L_β` of the constructible hierarchy that satisfies
  ZFC all transitive models of ZFC have the height of the first such level. Such an `x` is a
  subset of `ω ∈ M`, so the example applies to this question.
* The asker replied that for a proper class `M` the closure of `M ∪ {x}` under the Gödel
  operations (as in Jech 13.24) is an inner model of ZF, but that for a set `M`, by the linked
  answer, such an `M[x]` need not exist. So the asker accepted the answer no for set models.
* The same accepted answer adds a positive remark: if some model `N` of ZF contains `M` and
  `x`, and `x` is a set of ordinals in `N`, then a least model of ZFC containing `M` and `x`
  exists, by closing `M` and `x` under the Gödel operations inside `N`. Any `x ⊆ a ∈ M` can be
  traded for a set of ordinals through a bijection in `M`, which every competitor contains, so
  if the remark is correct as stated, a least model exists whenever some model exists. Its
  sketch reads like the proper class case, with `M` a class of `N` of the same height: when
  every model containing `M` and `x` is taller than `M` (for example when `x` codes the height
  of `M`), the Gödel closure of `M ∪ {x}` has the height of `M` and so is not a model of ZF. A
  2014 comment asking for a reference got no reply.
* E. Jeřábek cites a theorem that Balcar and Štěpánek attribute to Vopěnka and Balcar: if
  `M ⊆ N` are transitive models of ZF, `s ∈ N`, `s ⊆ M`, and `M[s] = {r[s] : r ∈ M}` (with
  `r[s]` the image of `s` under the relation `r`) is closed under difference, then `M[s]` is the
  least transitive model of ZF containing `M ∪ {s}`, and `M[s] = M[G]` for a generic filter `G`
  on an `M`-complete Boolean algebra in `M`.

## What `main` states

The question is read as asked in ZFC, about an arbitrary universe of sets. `main` asserts that
every transitive model `U` of ZFC, taken as the universe of sets, satisfies the affirmative
answer: for every transitive model `M ∈ U` of ZFC and every `x ∈ U` that is a subset of some
element of `M`, some transitive model `N ∈ U` of ZFC with `M ⊆ N` and `x ∈ N` is contained in
every transitive model `N' ∈ U` of ZFC with `M ⊆ N'` and `x ∈ N'`. A disproof of `main` (a
universe `U` containing such `M` and `x` but no least model for them) answers no.

The answer is known: no, by the example above (an argument, not checked in Lean). Take
`U = L_β` for the second ordinal `β` such that `L_β` satisfies ZFC (`ZFSet.{u}` contains such
levels), `M = L_α` for the first, and `x ∈ U` a real coding `α`, which is countable in `U` by
condensation. Every transitive model of ZFC in `U` has height `α`, and none of them contains
`x`, so `U` has no model at all containing `M` and `x`. So `main` is false by this argument,
and a disproof would formalize the answer that the thread already gives: the person reviewing
should decide whether the problem should be listed at all.

## Modelling choices

* Why a universe `U`: `ZFSet.{u}` itself satisfies ZFC, and inside it every `M` and `x` lie in
  some transitive model of ZFC (an argument, not checked in Lean: Löwenheim–Skolem, then the
  Mostowski collapse, which fixes `M` and `x` because `x ⊆ M`). Stated directly in `ZFSet.{u}`,
  the question would become the narrower one of whether a least model exists whenever some
  model exists, which the thread does not settle (see the positive remark above) and which is
  not the question asked: a proof of that version would be filed as a yes to this question,
  against the answer of the thread. The negative answer needs universes without such models,
  so the universe of sets is an arbitrary transitive model `U` of ZFC, itself an element of
  `ZFSet.{u}`, and `M`, `x`, `N` and `N'` are elements of `U`. Being a transitive model of ZFC
  and being a subset mean the same inside a transitive model of ZFC as outside it, so `main`
  says exactly that `U` satisfies the affirmative answer. Only transitive `U` are used: the
  known counterexample is transitive.
* Can we define a least model is read as: does a least model exist. Least means least for
  inclusion (contained in every competitor), not merely minimal. How to define it (an explicit
  construction) is not part of the statement.
* `M ⊂ M[x]` is read as the inclusion `M ⊆ N`, which may be an equality: for `x ∈ M` the least
  model is `M` itself. Contains M and {x} means `M ⊆ N` and `x ∈ N`.
* No condition on the height of `N` or of the competitors `N'`: they are all transitive models
  of ZFC in `U` containing `M` and `x`, of any ordinal height, as the question literally says.
  This matches the known case quoted in the question: for an `M`-generic filter `G`, `M[G]` is
  contained in every transitive model of ZF that contains `M` and `G`, whatever its height,
  because the values of names are computed by a recursion that is absolute.
* `M` is a set model (an element of `U`) of any cardinality, as in the known case, where `M[x]`
  is the set of values of names; the question does not ask for countability. Proper class
  models are not covered; for them the asker notes that the Gödel closure of `M ∪ {x}` is an
  inner model of ZF. Sets are `ZFSet.{u}` for an arbitrary universe `u`.
* A transitive model of ZFC is a transitive set `M` such that `(M, ∈)` satisfies every axiom of
  ZFC, each axiom written relativized to `M` (`IsTransitiveZFCModel`). Extensionality and
  Foundation hold in every transitive set, as membership of `ZFSet` is extensional and well
  founded, so they are not listed. Pairing, union and infinity are written as `{a, b} ∈ M`,
  `⋃₀ a ∈ M` and `ω ∈ M`, power set as: some `p ∈ M` contains every element of `M` that is a
  subset of `a`; for a transitive `M` satisfying Separation these are equivalent to the
  relativized axioms. Separation and Replacement are the full schemas: every first-order formula
  of the language with one binary relation symbol, interpreted as membership, and equality, with
  finitely many parameters from `M`. Choice is the well-ordering theorem: every `a ∈ M` has a
  strict well-order `r ∈ M`, a set of Kuratowski pairs, whose well-foundedness is tested on the
  nonempty subsets of `a` that belong to `M`.

Lean checks outside this file: the copies of `ZFSet.{u+1}` and of `ZFSet.{u}` inside
`ZFSet.{u+2}` both satisfy `IsTransitiveZFCModel`, and the second is an element of the first, so
the hypotheses of `main` can be met in `ZFSet.{u+2}` for every `u`. In that instance every
subset of an element of `M` already belongs to `M`, so the hypotheses force `x ∈ M`, and `M`
itself is the least model: only this trivial case is witnessed in Lean. An instance with
`x ∉ M` needs a model `M` that leaves out some subsets of its elements, such as a countable one,
and none was built in Lean. The Separation and Replacement clauses give `a ∩ b` and `{c}` from
the formulas `v₀ ∈ v₁` and `v₁ = v₂` with the intended order of variables, and short tactic
calls (`aesop`, `simp`, `tauto`, `grind`) neither prove nor refute `main`.
-/

namespace OMA.S_mo_93067

universe u

open FirstOrder

/-- The relation symbols of the language of set theory: a single binary symbol, read as
membership. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The first-order language of set theory: no function symbols and one binary relation symbol.
Equality is part of every first-order language in Mathlib. -/
def setLang : Language :=
  ⟨fun _ => Empty, SetRel⟩

/-- The elements of a set `M` as a structure for `setLang`, the relation symbol read as
membership. -/
abbrev memStructure (M : ZFSet.{u}) : setLang.Structure {x : ZFSet.{u} // x ∈ M} where
  funMap := fun f => nomatch f
  RelMap := fun {_} r =>
    match r with
    | .mem => fun v => (v 0).1 ∈ (v 1).1

/-- `Sat M φ a`: the formula `φ` holds in `(M, ∈)` when its free variables take the values
`a`. -/
def Sat {n : ℕ} (M : ZFSet.{u}) (φ : setLang.Formula (Fin n))
    (a : Fin n → {x : ZFSet.{u} // x ∈ M}) : Prop :=
  letI := memStructure M
  φ.Realize a

/-- `r` is, as seen in `M`, a strict well-order of `a`: a set of Kuratowski pairs of elements of
`a` that is irreflexive, transitive and total on `a`, such that every nonempty subset of `a`
belonging to `M` has an `r`-minimal element. -/
def WellOrdersIn (M a r : ZFSet.{u}) : Prop :=
  r ⊆ a.prod a ∧
  (∀ x ∈ a, ZFSet.pair x x ∉ r) ∧
  (∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a,
    ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r) ∧
  (∀ x ∈ a, ∀ y ∈ a, x = y ∨ ZFSet.pair x y ∈ r ∨ ZFSet.pair y x ∈ r) ∧
  (∀ b ∈ M, b ⊆ a → b ≠ ∅ → ∃ x ∈ b, ∀ y ∈ b, ZFSet.pair y x ∉ r)

/-- `M` is a transitive set model of ZFC: `M` is transitive (so Extensionality and Foundation
hold in `(M, ∈)`) and satisfies the other axioms of ZFC, relativized to `M`. -/
structure IsTransitiveZFCModel (M : ZFSet.{u}) : Prop where
  /-- `M` is transitive: its elements are subsets of `M`. -/
  transitive : M.IsTransitive
  /-- Infinity: the von Neumann ordinal `ω` belongs to `M`. -/
  infinity : ZFSet.omega ∈ M
  /-- Pairing. -/
  pairing : ∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{u}) ∈ M
  /-- Union. -/
  union : ∀ a ∈ M, ZFSet.sUnion a ∈ M
  /-- Power set: some `p ∈ M` contains every element of `M` that is a subset of `a`. -/
  powerset : ∀ a ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ⊆ a → z ∈ p
  /-- Choice, as the well-ordering theorem. -/
  choice : ∀ a ∈ M, ∃ r ∈ M, WellOrdersIn M a r
  /-- Separation schema: for every formula `φ(z, p₁, …, pₙ)` and parameters `p` from `M`, the
  set of `z ∈ a` with `(M, ∈) ⊨ φ(z, p)` belongs to `M`, for every `a ∈ M`. -/
  separation : ∀ (n : ℕ) (φ : setLang.Formula (Fin (n + 1)))
      (p : Fin n → {x : ZFSet.{u} // x ∈ M}), ∀ a ∈ M,
    ZFSet.sep (fun z => ∃ h : z ∈ M, Sat M φ (Fin.cons ⟨z, h⟩ p)) a ∈ M
  /-- Replacement schema: if the formula `φ(x, y, p₁, …, pₙ)` with parameters `p` from `M`
  assigns in `(M, ∈)` to every element `x` of `a ∈ M` a unique `y ∈ M`, the set of these `y`
  belongs to `M`. -/
  replacement : ∀ (n : ℕ) (φ : setLang.Formula (Fin (n + 2)))
      (p : Fin n → {x : ZFSet.{u} // x ∈ M}) (a : {x : ZFSet.{u} // x ∈ M}),
    (∀ x : {x : ZFSet.{u} // x ∈ M}, x.1 ∈ a.1 →
      ∃! y : {x : ZFSet.{u} // x ∈ M}, Sat M φ (Fin.cons x (Fin.cons y p))) →
    ∃ b : {x : ZFSet.{u} // x ∈ M}, ∀ y : {x : ZFSet.{u} // x ∈ M},
      y.1 ∈ b.1 ↔ ∃ x : {x : ZFSet.{u} // x ∈ M}, x.1 ∈ a.1 ∧ Sat M φ (Fin.cons x (Fin.cons y p))

/-- MathOverflow 93067, read in ZFC (false by the argument of the thread, not checked in Lean,
see the module docstring): in every transitive model `U` of ZFC, taken as the universe of sets,
for every transitive model `M ∈ U` of ZFC and every `x ∈ U` that is a subset of an element of
`M`, there is a least (for inclusion) transitive model `N ∈ U` of ZFC with `M ⊆ N` and
`x ∈ N`. -/
theorem main : ∀ U M x : ZFSet.{u}, IsTransitiveZFCModel U → M ∈ U → x ∈ U →
    IsTransitiveZFCModel M → (∃ y ∈ M, x ⊆ y) →
    ∃ N ∈ U, IsTransitiveZFCModel N ∧ M ⊆ N ∧ x ∈ N ∧
      ∀ N' ∈ U, IsTransitiveZFCModel N' → M ⊆ N' → x ∈ N' → N ⊆ N' := by
  sorry

end OMA.S_mo_93067

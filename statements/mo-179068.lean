import Mathlib

/-!
# A question about cardinal numbers when the Axiom of Choice is absent

Source: https://mathoverflow.net/questions/179068 (Garabed Gulbenkian, 21 August 2014)
Credit: @happyc0der

## The question

Quoted from the source (its inner quotation marks dropped):

The Axiom of Choice constrains every set of cardinal numbers which is linearly ordered by
size to be well-ordered. By contrast, does ZF - without the Axiom of Choice (but with the
Axiom of Foundation) - allow complete liberty in the ordering of cardinal numbers by size?
More precisely: Is the following statement consistent with ZF?

  If S is any linearly ordered set, there exists a set of cardinal numbers which is
  linearly ordered according to size and which is ordinally similar to S.

Conventions: `|A| ≤ |B|` means that there is an injection `A → B` (as on the site), and
`|A| < |B|` means `|A| ≤ |B|` and `|A| ≠ |B|`, that is, an injection `A → B` and no
bijection `A → B` (by Cantor-Schröder-Bernstein, provable in ZF, equivalently: no injection
`B → A`). Ordinally similar means order-isomorphic.

## What `main` asserts

Write φ for the displayed statement. `main` asserts the answer yes: ZF + φ is consistent.
The asker wrote in a comment that he had expected no, but the comments and the literature
cited under Status below indicate yes. A disproof of `main` answers no: it shows that every
countable model of ZF fails φ, hence (by the completeness theorem) that ZF proves the
negation of φ.

## Modelling choices

* Consistency as a countable model. By the completeness theorem and the downward
  Löwenheim-Skolem theorem (the language is countable), ZF + φ is consistent if and only if
  it has a countable model, that is, a relation `E : ℕ → ℕ → Prop` read as membership. So
  `main` is `∃ E, ModelsZF E ∧ EveryLinearOrderEmbeds E`, in the style of the merged
  statements `wp-is-oca-the-open-coloring-axiom-consistent-with-2-aleph-0-aleph-2` and
  `erdos-1170`. Lean's own logic proves that ZF has a countable model (Mathlib's `ZFSet` is
  a model of ZF, and the downward Löwenheim-Skolem theorem gives a countable one), so
  `main` is equivalent in Lean to the relative form
  `(∃ E, ModelsZF E) → ∃ E, ModelsZF E ∧ EveryLinearOrderEmbeds E`
  used by `statements/wp-consistency.lean`.
* `ModelsZF E` is the list of ZFC clauses of the merged precedent
  `statements/wp-consistency.lean` with the Choice clause removed and Foundation kept:
  Extensionality, Empty set, Pairing, Union, Power set, Infinity, Foundation, and the
  Separation and Replacement schemes for every first-order formula of the membership
  language (Mathlib's `FirstOrder.Language.Formula`) with parameters.
* Every notion is internal to the model: Kuratowski ordered pairs, functions whose graph is
  an element of the model, injections and bijections; so `|a| ≤ |b|` and `|a| < |b|` are
  evaluated in the model, and the quantifier over linearly ordered sets ranges over the
  model's elements; so `EveryLinearOrderEmbeds E` is the truth in `(ℕ, E)` of a single
  first-order sentence, namely φ. A linearly ordered set is a pair `(S, R)` of elements
  with `R ⊆ S × S` a strict linear order on `S` (irreflexive, transitive, trichotomous);
  the strict and the non-strict readings are interchangeable.
* Cardinal numbers. In ZF with Foundation the cardinal number of a set `A` is its Scott
  cardinal: the set of all sets of least rank that are equinumerous with `A`. Instead of
  defining rank inside the model, a cardinal number is represented by a cardinal class: a
  nonempty set of pairwise equinumerous sets (`IsCardinalClass`), whose size is the size of
  any of its members. `EmbedsInCardinals E S R` asks for a set `C` of cardinal classes and a
  function `F` from `S` onto `C` such that, for `s, t ∈ S` and all members `a` of `F s` and
  `b` of `F t`, `s R t ↔ |a| < |b|`. Then `F` is injective, distinct members of `C` have
  distinct sizes, any two members of `C` are comparable in size, and `F` is an order
  isomorphism from `(S, R)` onto `C` ordered by size: `C` is a set of cardinal numbers,
  linearly ordered according to size and ordinally similar to `S`. Under Foundation this is
  equivalent to the literal statement with Scott cardinals: a Scott cardinal is a cardinal
  class, and conversely Replacement sends each `F s` to the Scott cardinal of its members,
  which does not depend on the member chosen. Nonemptiness of a cardinal class matters: with
  empty classes the condition on members would hold vacuously.
* Not encoded: the source's last paragraph. Even without Foundation, where Scott cardinals
  are not available, one can order the sets (the source calls it a partial ordering; it is
  a preorder): `A` precedes `B` if there is an injection `A → B`, and `A` strictly precedes
  `B` if there is an injection `A → B` but no mapping of `A` onto `B`. The source adds that
  one could ask the same question about the linearly ordered subsets of this class
  (presumably: is it consistent with ZF without Foundation that every linearly ordered set
  is order-isomorphic to a set of sets which strict precedence orders linearly?). The site
  lists it as a secondary question; `main` states only the primary question.

## Status

There are no answers on MathOverflow. In a comment (score 9) Asaf Karagila wrote that the
tentative answer is yes, and that he planned to treat partial orders instead of linear
orders; in another he recalled that each single partial order embeds into the cardinals of
some extension, while the question reverses the quantifiers (one model for all linear
orders). The literature answers yes, even for partial orders: M. Forti and F. Honsell, The
consistency of the axiom of universality for the ordering of cardinalities, J. Symbolic
Logic 50 (1985) 502-509, and A. Karagila, Iterated failures of choice, arXiv:1911.09285
(Sections 5.1 and 5.8, item (3)): starting from a model of ZFC there is a model of ZF in
which every partial order `P` is realised by cardinals, that is, by sets `X p` with
`|X p| ≤ |X q|` if and only if `p ≤ q`. For a linear order, `F s = {X s}` then witnesses
`EmbedsInCardinals`. So `main` is expected to be true; a proof in Lean would need
symmetric extensions.
-/

namespace OMA.S_mo_179068

open FirstOrder

/-- A membership relation on the countable universe `ℕ`: `E x y` reads `x ∈ y`. -/
abbrev Membership := ℕ → ℕ → Prop

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

/-- The first-order language of set theory: one binary relation symbol and no functions. -/
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

abbrev setStructure (E : Membership) : setLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

/-- Truth of a first-order formula of set theory in `(ℕ, E)` under an assignment. -/
def Satisfies (E : Membership) {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  letI := setStructure E
  φ.Realize v

section InternalSets

variable (E : Membership)

def IsEmptySet (a : ℕ) : Prop :=
  ∀ x, ¬ E x a

def IsSubset (a b : ℕ) : Prop :=
  ∀ x, E x a → E x b

/-- `p = {a, b}`. -/
def IsPair (p a b : ℕ) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

/-- `u = ⋃ a`. -/
def IsUnion (u a : ℕ) : Prop :=
  ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

/-- `s = a ∪ {a}`. -/
def IsSuccessor (s a : ℕ) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def IsInductive (a : ℕ) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧
  ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

/-- `p` is the Kuratowski pair `(a, b) = {{a}, {a, b}}`. -/
def IsOrderedPair (p a b : ℕ) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

/-- The pair `(a, b)` belongs to `f`. -/
def GraphValue (f a b : ℕ) : Prop :=
  ∃ p, E p f ∧ IsOrderedPair E p a b

/-- A function whose graph, domain and codomain are all elements of the model. -/
def IsFunction (f a b : ℕ) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y) ∧
  ∀ x, E x a → ∃! y, E y b ∧ GraphValue E f x y

/-- `f` is an injection from `a` to `b`. -/
def IsInjection (f a b : ℕ) : Prop :=
  IsFunction E f a b ∧
    ∀ x x' y, E x a → E x' a → GraphValue E f x y → GraphValue E f x' y → x = x'

/-- There is a bijection from `a` onto `b`. -/
def HasBijection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ y, E y b → ∃! x, E x a ∧ GraphValue E f x y

/-- `|a| ≤ |b|`: there is an injection from `a` to `b` in the model. -/
def CardLE (a b : ℕ) : Prop :=
  ∃ f, IsInjection E f a b

/-- `|a| < |b|`: `|a| ≤ |b|` and `|a| ≠ |b|`. -/
def CardLT (a b : ℕ) : Prop :=
  CardLE E a b ∧ ¬ HasBijection E a b

def SatisfiesSeparation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ) (a : ℕ),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

def SatisfiesReplacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → ℕ) (a : ℕ),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- ZF with Foundation and without Choice: the clauses of `ModelsZFC` in
`statements/wp-consistency.lean` without its Choice clause, the two schemes tested on all
first-order formulas with parameters. -/
def ModelsZF : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, IsEmptySet E a) ∧
  (∀ a b, ∃ p, IsPair E p a b) ∧
  (∀ a, ∃ u, IsUnion E u a) ∧
  (∀ a, ∃ p, ∀ x, E x p ↔ IsSubset E x a) ∧
  (∃ a, IsInductive E a) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  SatisfiesSeparation E ∧ SatisfiesReplacement E

/-- The pair `(s, t)` belongs to the relation `R`. -/
def Rel (R s t : ℕ) : Prop :=
  ∃ p, E p R ∧ IsOrderedPair E p s t

/-- `R ⊆ S × S` is a strict linear order on `S`: irreflexive, transitive, trichotomous. -/
def IsStrictLinearOrderOn (S R : ℕ) : Prop :=
  (∀ p, E p R → ∃ s t, E s S ∧ E t S ∧ IsOrderedPair E p s t) ∧
  (∀ s, E s S → ¬ Rel E R s s) ∧
  (∀ s t u, E s S → E t S → E u S → Rel E R s t → Rel E R t u → Rel E R s u) ∧
  (∀ s t, E s S → E t S → s = t ∨ Rel E R s t ∨ Rel E R t s)

/-- A cardinal class: a nonempty set of pairwise equinumerous sets. It stands for one
cardinal number, the common size of its members (for instance a Scott cardinal). -/
def IsCardinalClass (c : ℕ) : Prop :=
  (∃ a, E a c) ∧ ∀ a b, E a c → E b c → HasBijection E a b

/-- `(S, R)` is order-isomorphic to a set `C` of cardinal numbers ordered by size: `F` maps
`S` onto the set `C` of cardinal classes, and `s R t` holds exactly when the members of
`F s` are strictly smaller than the members of `F t`. -/
def EmbedsInCardinals (S R : ℕ) : Prop :=
  ∃ F C, IsFunction E F S C ∧
    (∀ c, E c C → ∃ s, E s S ∧ GraphValue E F s c) ∧
    (∀ c, E c C → IsCardinalClass E c) ∧
    ∀ s t c d a b, E s S → E t S → GraphValue E F s c → GraphValue E F t d →
      E a c → E b d → (Rel E R s t ↔ CardLT E a b)

/-- The statement φ inside the model: every linearly ordered set is order-isomorphic to a
set of cardinal numbers linearly ordered by size. -/
def EveryLinearOrderEmbeds : Prop :=
  ∀ S R, IsStrictLinearOrderOn E S R → EmbedsInCardinals E S R

end InternalSets

/-- Answer yes: some countable model of ZF (with Foundation, without Choice) satisfies the
statement that every linearly ordered set is order-isomorphic to a set of cardinal numbers
ordered by size; that is, the statement is consistent with ZF. -/
theorem main : ∃ E : Membership, ModelsZF E ∧ EveryLinearOrderEmbeds E := by
  sorry

end OMA.S_mo_179068

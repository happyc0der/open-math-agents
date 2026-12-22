import Mathlib.ModelTheory.Semantics

/-!
# Can Friedman's property fail at or above a supercompact cardinal?

Source: https://mathoverflow.net/questions/458298
Credit: @gawydion

For a regular cardinal `κ > ℵ₁`, Friedman's property `FP_κ` states that every
stationary subset `S ⊆ κ` consisting of ordinals of countable cofinality contains
a closed subset of order type `ω₁` (i.e. the range of a strictly increasing
continuous map from `ω₁` into `S`). We formalize supercompactness via the
combinatorial characterization in terms of `μ`-complete normal fine ultrafilters
on `P_μ(λ)` for every cardinal `λ ≥ μ`.

Correction: the question asks whether it is consistent that `FP_κ` fails at or
above a supercompact cardinal, but the merged `main` asserted that such cardinals
exist in Lean's `Type 0`, which implies a measurable cardinal there, so Lean can
neither prove nor refute it. `main` now states the relative consistency over ZFC
plus a supercompact cardinal, with consistency expressed by countable models
(first-order completeness and downward Löwenheim–Skolem). Every notion is read
inside the model: its clubs, stationary sets, functions and ultrafilters are sets
of the model. The ZFC model and the supercompactness clauses are adapted from the
project's merged statement wp-consistency.
-/

namespace OMA.S_mo_458298

open FirstOrder

/-- A countable structure for the language of set theory: `E x a` reads `x ∈ a`. -/
abbrev Membership := ℕ → ℕ → Prop

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

abbrev setStructure (E : Membership) : setLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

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

def IsPair (p a b : ℕ) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

def IsUnion (u a : ℕ) : Prop :=
  ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

def IsSuccessor (s a : ℕ) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def IsInductive (a : ℕ) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧
  ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

def IsOrderedPair (p a b : ℕ) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

def GraphValue (f a b : ℕ) : Prop :=
  ∃ p, E p f ∧ IsOrderedPair E p a b

/-- A function whose graph, domain and codomain are all elements of the model. -/
def IsFunction (f a b : ℕ) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y) ∧
  ∀ x, E x a → ∃! y, E y b ∧ GraphValue E f x y

def HasBijection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ y, E y b → ∃! x, E x a ∧ GraphValue E f x y

def SatisfiesSeparation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ) (a : ℕ),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

def SatisfiesReplacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → ℕ) (a : ℕ),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- ZFC, with the two schemes tested on all first-order formulas with parameters. -/
def ModelsZFC : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, IsEmptySet E a) ∧
  (∀ a b, ∃ p, IsPair E p a b) ∧
  (∀ a, ∃ u, IsUnion E u a) ∧
  (∀ a, ∃ p, ∀ x, E x p ↔ IsSubset E x a) ∧
  (∃ a, IsInductive E a) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  SatisfiesSeparation E ∧ SatisfiesReplacement E ∧
  (∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ u f, IsUnion E u a ∧ IsFunction E f a u ∧
      ∀ x y, E x a → GraphValue E f x y → E y x)

def IsTransitiveSet (a : ℕ) : Prop :=
  ∀ x y, E x a → E y x → E y a

def IsOrdinal (a : ℕ) : Prop :=
  IsTransitiveSet E a ∧ (∀ x, E x a → IsTransitiveSet E x) ∧
    ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

def IsCardinal (a : ℕ) : Prop :=
  IsOrdinal E a ∧ ∀ b, E b a → ¬ HasBijection E b a

def IsOmega (a : ℕ) : Prop :=
  IsOrdinal E a ∧ IsInductive E a ∧ ∀ b, IsInductive E b → IsSubset E a b

/-- `b` is the least cardinal above the cardinal `a`. -/
def IsNextCardinal (a b : ℕ) : Prop :=
  IsCardinal E b ∧ E a b ∧ ∀ c, E a c → E c b → ¬ IsCardinal E c

def SmallerThan (a κ : ℕ) : Prop :=
  ∃ b, E b κ ∧ HasBijection E b a

def IsSmallPowerset (S κ target : ℕ) : Prop :=
  ∀ x, E x S ↔ IsSubset E x target ∧ SmallerThan E x κ

/-- A proper internal ultrafilter closed under the internally small intersections. -/
def IsCompleteUltrafilter (U S κ : ℕ) : Prop :=
  E S U ∧
  (∀ e, IsEmptySet E e → ¬ E e U) ∧
  (∀ A, E A U → IsSubset E A S) ∧
  (∀ A B, E A U → IsSubset E A B → IsSubset E B S → E B U) ∧
  (∀ A, IsSubset E A S → E A U ∨
    ∃ B, E B U ∧ ∀ x, E x B ↔ E x S ∧ ¬ E x A) ∧
  (∀ F, IsSubset E F U → SmallerThan E F κ →
    ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧ ∀ B, E B F → E x B)

def IsFine (U S target : ℕ) : Prop :=
  ∀ a, E a target → ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧ E a x

/-- Normality is closure under diagonal intersections of internal families. -/
def IsNormal (U S target : ℕ) : Prop :=
  ∀ f, IsFunction E f target U →
    ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧
      ∀ a B, E a x → GraphValue E f a B → E x B

/-- A cardinal `μ` is supercompact in the model if `μ > ℵ₀` and for every cardinal
`λ ≥ μ` of the model there is a `μ`-complete, fine, normal ultrafilter on
`P_μ(λ) = {x ⊆ λ | #x < μ}`. -/
def IsSupercompact (μ : ℕ) : Prop :=
  IsCardinal E μ ∧ (∃ omega, IsOmega E omega ∧ E omega μ) ∧
    ∀ target, IsCardinal E target → (μ = target ∨ E μ target) →
      ∃ S U, IsSmallPowerset E S μ target ∧ IsCompleteUltrafilter E U S μ ∧
        IsFine E U S target ∧ IsNormal E U S target

/-- `X` is unbounded in the ordinal `α`: every `γ < α` lies below some member of `X`. -/
def IsUnboundedIn (X α : ℕ) : Prop :=
  ∀ γ, E γ α → ∃ β, E β X ∧ E γ β

/-- `κ` is a regular cardinal: no unbounded subset of `κ` has fewer than `κ` elements. -/
def IsRegularCardinal (κ : ℕ) : Prop :=
  IsCardinal E κ ∧ ∀ X, IsSubset E X κ → IsUnboundedIn E X κ → ¬ SmallerThan E X κ

/-- The ordinal `α` has countable cofinality: some countably infinite subset of `α` is
unbounded in `α`. Here `omega` is the model's `ω`. -/
def HasCountableCofinality (omega α : ℕ) : Prop :=
  ∃ X, IsSubset E X α ∧ IsUnboundedIn E X α ∧ HasBijection E omega X

/-- `j` is a limit ordinal: a nonzero ordinal with no largest element. -/
def IsLimitOrdinal (j : ℕ) : Prop :=
  IsOrdinal E j ∧ (∃ i, E i j) ∧ ∀ i, E i j → ∃ k, E k j ∧ E i k

/-- A subset `C` of `κ` is closed and unbounded (club) in `κ`: it is unbounded, and it
contains every nonzero `α < κ` in which it is unbounded. -/
def IsClub (κ C : ℕ) : Prop :=
  IsSubset E C κ ∧ IsUnboundedIn E C κ ∧
    ∀ α, E α κ → (∃ β, E β α) →
      (∀ β, E β α → ∃ γ, E γ C ∧ E β γ ∧ E γ α) → E α C

/-- A subset `S` of `κ` is stationary in `κ` if it meets every club subset of `κ`
that is a set of the model. -/
def IsStationary (κ S : ℕ) : Prop :=
  IsSubset E S κ ∧ ∀ C, IsClub E κ C → ∃ x, E x S ∧ E x C

/-- `f` is a strictly increasing continuous map from `ω₁` into `S`, so its range is a
closed subset of `S` of order type `ω₁`. -/
def IsClosedCopy (ω₁ S f : ℕ) : Prop :=
  IsFunction E f ω₁ S ∧
    (∀ i j x y, E i j → E j ω₁ → GraphValue E f i x → GraphValue E f j y → E x y) ∧
    ∀ j x, E j ω₁ → IsLimitOrdinal E j → GraphValue E f j x →
      ∀ γ, E γ x → ∃ i y, E i j ∧ GraphValue E f i y ∧ E γ y

/-- Friedman's property `FP_κ` in the model: every stationary subset of `κ` of ordinals
of countable cofinality contains a closed subset of order type `ω₁`. Here `omega` and
`ω₁` are the model's `ω` and `ω₁`. -/
def FriedmanProperty (omega ω₁ κ : ℕ) : Prop :=
  ∀ S, IsStationary E κ S → (∀ α, E α S → HasCountableCofinality E omega α) →
    ∃ f, IsClosedCopy E ω₁ S f

end InternalSets

/-- Is it consistent that Friedman's property `FP_κ` fails at a regular `κ > ω₁` that is
supercompact or has a supercompact below it? Stated relative to ZFC plus a supercompact
cardinal: if that theory has a model, so does ZFC plus such a failure. -/
theorem main :
    (∃ E : Membership, ModelsZFC E ∧ ∃ μ, IsSupercompact E μ) →
      ∃ E : Membership, ModelsZFC E ∧
        ∃ omega ω₁ κ, IsOmega E omega ∧ IsNextCardinal E omega ω₁ ∧
          E ω₁ κ ∧ IsRegularCardinal E κ ∧
          (∃ μ, (μ = κ ∨ E μ κ) ∧ IsSupercompact E μ) ∧
          ¬ FriedmanProperty E omega ω₁ κ := by
  sorry

end OMA.S_mo_458298

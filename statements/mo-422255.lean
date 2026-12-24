import Mathlib

/-!
# Π⁰₂ singleton of minimal arithmetic degree?

Source: https://mathoverflow.net/questions/422255 (asked by Peter Gerdes, 2022-05-11; no answers)
Credit: @happyc0der

The question, verbatim apart from typesetting:

  Is it known if there is a Π⁰₂ singleton of minimal arithmetic degree?

  To elaborate a bit, this is asking whether there is a non-arithmetic set X such that for any
  Y arithmetic in X either Y is arithmetic or X is arithmetic in Y (remember, being arithmetic
  in another set is equivalent to being computable from some finite jump) with X being the
  unique element of 2^ω satisfying some Π⁰₂ formula.

The asker adds that the Π⁰₂ singletons include all α-REA sets, that the existence of an ω-REA
set of minimal arithmetic degree is still open as far as they know, and wonders whether the
arithmetic analogue of the e-splitting tree construction of a minimal degree could produce such
a singleton. These remarks are background and are not formalized.

Direction. `main` asserts the positive answer: some set X ⊆ ℕ is a Π⁰₂ singleton of minimal
arithmetic degree. This is Corollary 4.3 of P. M. Gerdes, A Π⁰₂ singleton of minimal arithmetic
degree, arXiv:2308.12102 (written by the asker after the question). A disproof of `main` would
answer the question no.

Modelling choices.
* Sets of naturals are `Set ℕ`, and 2^ω is identified with `Set ℕ` through characteristic
  functions. All the sets X, Y, Z of the question range over `Set ℕ`.
* Oracles. A set A is handed to Mathlib's relative computability as its characteristic function
  `chi A : ℕ →. ℕ` (total, value 1 on members and 0 elsewhere). A is Turing reducible to X when
  `TuringReducible (chi A) (chi X)`, i.e. `RecursiveIn {chi X} (chi A)`.
* Arithmetic in (`ArithIn X A`: A is arithmetic in X). The least class of sets that contains every
  set Turing reducible to X and is closed under complement and under projection along `Nat.pair`
  (from B to the set of k such that `Nat.pair k m ∈ B` for some m). Each set of this class is
  defined by a first-order arithmetic formula with X as a set constant. Conversely, by the prenex
  normal form a set defined by such a formula is Σ⁰ₙ in X for some n, so it arises from an
  X-computable set by alternating projections and complements (tuples of numbers coded with
  `Nat.pair`). Hence the class is exactly the class of sets
  arithmetic in X, and by the relativized correspondence between the arithmetic hierarchy and
  the Turing jumps (Post) these are the sets computable from some finite jump X^(n), the
  characterization recalled in the question. Mathlib has no Turing jump, so the class is defined
  directly by its closure properties.
* Arithmetic (`IsArithmetic`): arithmetic in the empty set.
* Minimal arithmetic degree (`HasMinimalArithDegree X`), exactly as spelled out in the source:
  X is not arithmetic, and every Y arithmetic in X is arithmetic or has X arithmetic in it.
  Equivalently, the arithmetic degree of X is not the least degree and the least degree is the
  only arithmetic degree strictly below it.
* Π⁰₂ singleton (`IsPi02Singleton X`), lightface (the formula has no set parameter): there is a
  computable Boolean function R on pairs (finite binary string, natural number) such that X is
  the only Z ⊆ ℕ with ∀ n, ∃ m, R (Z ↾ m, n) = true, where Z ↾ m is the list [Z(0), …, Z(m-1)]
  (`initSeg`). This is the standard normal form of Π⁰₂ classes of Cantor space, as in Section 2.3
  of the cited paper (X in the class iff ∀ x ∃ y R(X ↾ y, x, y) with R computable; the length y
  is read off the string). A Π⁰₂ formula ∀ x ∃ y θ with θ bounded only queries Z below a bound
  computable from x and y, which gives this form; conversely this form is Π⁰₂. Number constants
  of the formula are absorbed into R.
-/

namespace OMA.S_mo_422255

open Classical in
/-- The characteristic function of a set `A ⊆ ℕ`, as a total oracle `ℕ →. ℕ`
(value `1` on members of `A`, `0` elsewhere). -/
noncomputable def chi (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (if n ∈ A then 1 else 0)

/-- `ArithIn X A`: the set `A` is arithmetic in the set `X`. This is the least class of sets
that contains the sets Turing reducible to `X` and is closed under complement and under
projection along `Nat.pair`: the sets definable in first-order arithmetic with `X` as a set
constant, equivalently the sets computable from some finite Turing jump of `X`. -/
inductive ArithIn (X : Set ℕ) : Set ℕ → Prop
  /-- Every set Turing reducible to `X` is arithmetic in `X`. -/
  | computable {A : Set ℕ} : TuringReducible (chi A) (chi X) → ArithIn X A
  /-- Closure under complement. -/
  | compl {A : Set ℕ} : ArithIn X A → ArithIn X Aᶜ
  /-- Closure under projection: `k` is in the new set iff `Nat.pair k m ∈ B` for some `m`. -/
  | proj {B : Set ℕ} : ArithIn X B → ArithIn X {k | ∃ m, Nat.pair k m ∈ B}

/-- A set is arithmetic when it is arithmetic in the empty set. -/
def IsArithmetic (A : Set ℕ) : Prop :=
  ArithIn ∅ A

/-- `X` has minimal arithmetic degree, as spelled out in the source: `X` is not arithmetic,
and every `Y` arithmetic in `X` is either arithmetic or has `X` arithmetic in it. -/
def HasMinimalArithDegree (X : Set ℕ) : Prop :=
  ¬ IsArithmetic X ∧ ∀ Y : Set ℕ, ArithIn X Y → IsArithmetic Y ∨ ArithIn Y X

open Classical in
/-- The initial segment `Z ↾ m = [Z(0), …, Z(m-1)]` of (the characteristic function of) `Z`,
as a list of `m` bits. -/
noncomputable def initSeg (Z : Set ℕ) (m : ℕ) : List Bool :=
  (List.range m).map fun i => decide (i ∈ Z)

/-- `X` is a (lightface) Π⁰₂ singleton: for some computable `R` on pairs (finite binary
string, number), `X` is the unique `Z ⊆ ℕ` with `∀ n, ∃ m, R (Z ↾ m, n) = true`. -/
def IsPi02Singleton (X : Set ℕ) : Prop :=
  ∃ R : List Bool × ℕ → Bool, Computable R ∧
    ∀ Z : Set ℕ, (∀ n, ∃ m, R (initSeg Z m, n) = true) ↔ Z = X

/-- There is a Π⁰₂ singleton of minimal arithmetic degree (the positive answer). -/
theorem main : ∃ X : Set ℕ, IsPi02Singleton X ∧ HasMinimalArithDegree X := by
  sorry

end OMA.S_mo_422255

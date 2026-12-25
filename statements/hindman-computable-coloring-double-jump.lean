import Mathlib

/-!
# Is there a computable coloring whose Hindman solutions all compute ∅′′?

Source: https://arxiv.org/abs/2607.17666 (L. Liu and L. Patey, Hindman's theorem does not code
∅^(ω) in one application, 2026), as posed on the problem page
https://lefttosolve.com/p/hindman-computable-coloring-double-jump and in Question 3.4 of
L. Patey's course notes https://learning.ludovicpatey.com/courses/hindman-theorem/hindman-strength/
Credit: @happyc0der

## The claim

Problem page, verbatim apart from typesetting:

  Hindman's theorem: for every coloring c of the positive integers with 2 colors there is an
  infinite set H such that all finite sums of distinct elements of H get the same color. Is there
  a computable 2-coloring c such that every such H computes the double jump ∅′′?

Patey's notes, Question 3.4 (its third question): Is there a computable coloring all of whose
solutions compute ∅′′? There a solution to a coloring c : ℕ → k is an infinite set I such that
c is constant on FS(I), and FS(I) is the set of nonempty finite sums of distinct elements of I.
Theorem 1.1 of the source uses the same FS(H).

## Direction

The question is open: Patey's notes (checked up to December 2026) list it as unresolved, and no
source conjectures an answer. `main` asserts the positive answer: some computable 2-coloring
forces every solution to compute ∅′′. A proof of the negation of `main` answers the question
negatively.

## Modelling choices

* Colorings. A 2-coloring is `c : ℕ → Bool`, computable in Mathlib's sense (`Computable c`).
  The problem colors the positive integers; the value `c 0` plays no role, since only nonempty
  sums of positive integers are ever colored. Every computable coloring of the positive integers
  extends to such a `c`, and every such `c` restricts to one.
* Solutions (`IsHindmanSolution c H`): `H` is an infinite set of positive integers and there is
  one color `b` with `c (∑ x ∈ F, x) = b` for every nonempty finite set `F ⊆ H`. A `Finset` has
  no repeated elements, so these sums are exactly the finite sums of distinct elements of `H`;
  the empty sum is excluded, as in FS(H). Patey's notes color ℕ and allow 0 in a solution;
  removing 0 from a solution I gives a solution (FS of the smaller set lies inside FS(I)) of
  the same Turing degree, so for every coloring the two readings of every solution computes ∅′′
  agree.
* Computing (`SetTuringReducible A B`): Mathlib's Turing reducibility `TuringReducible` between
  the characteristic functions of `A` and `B`, used as total oracles with values 0 and 1.
* The double jump. Mathlib has no Turing jump. `ComputesDoubleJump H` says that every Σ⁰₂ set
  is computable from `H`. By Post's theorem this holds exactly when ∅′′ is computable from `H`:
  ∅′′ is itself Σ⁰₂, and every Σ⁰₂ set is many-one reducible to ∅′′, because it is computably
  enumerable relative to ∅′ (Post's theorem; see Soare, Recursively Enumerable Sets and Degrees,
  Chapter IV). So the statement does not depend on which of the usual definitions of ∅′′ is
  used; for instance ∅′′ is Turing equivalent to the Σ⁰₂-complete set of indices of finite
  computably enumerable sets.
* Σ⁰₂ sets (`IsSigma02 S`): `S = {e | ∃ x, ∀ y, R (e, x, y) = true}` for a computable
  `R : ℕ × ℕ × ℕ → Bool`. Blocks of like quantifiers contract to one by pairing, so this is the
  usual class of Σ⁰₂ sets of natural numbers.
* Number of colors. The problem page fixes 2 colors, and so does `main`. Patey's question does
  not fix the number of colors. A 2-coloring is also a k-coloring for every k ≥ 2, so a proof of
  `main` answers Patey's question positively as well. A disproof of `main` shows that no
  computable 2-coloring forces ∅′′; on its own it does not settle the version with more colors
  (Liao, Question 3 of arXiv 2206.06859, treats the number of colors as a separate issue).

## Known results (background, not formalized)

Blass, Hirst and Simpson (1987): some computable 2-coloring forces every solution to compute ∅′,
and every computable coloring has a solution computable from ∅^(ω+1). Liao (J. Symb. Log. 91,
2026): some computable coloring has no Π⁰₃ solution, hence no solution computable from ∅′′.
Liu and Patey (the source): for every non-arithmetic set C, every arithmetic coloring has a
solution that does not compute C; in particular no computable coloring forces ∅^(ω). None of
these decides whether ∅′′ can be forced.

## Controls (checked in Lean outside this file)

The constant coloring has the set of all positive integers as a solution. For the parity
coloring the even positive integers form a solution, while the odd numbers do not (1 and 1 + 3
get different colors). The halting set and the set of indices of finite computably enumerable
sets satisfy `IsSigma02`. The set of positive integers does not compute the halting set, so it
fails `ComputesDoubleJump`, and the constant coloring is not a witness for `main`.
-/

namespace OMA.S_hindman_computable_coloring_double_jump

open Classical in
/-- The characteristic function of a set `A ⊆ ℕ`, as a total oracle `ℕ →. ℕ`: value `1` on the
members of `A` and `0` elsewhere. -/
noncomputable def chi (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (if n ∈ A then 1 else 0)

/-- `SetTuringReducible A B`: the set `A` is computable from the set `B`, that is, Mathlib's
Turing reducibility holds between their characteristic functions. -/
def SetTuringReducible (A B : Set ℕ) : Prop :=
  TuringReducible (chi A) (chi B)

/-- `IsSigma02 S`: the set `S` is Σ⁰₂, that is `S = {e | ∃ x, ∀ y, R (e, x, y) = true}` for
some computable `R : ℕ × ℕ × ℕ → Bool`. -/
def IsSigma02 (S : Set ℕ) : Prop :=
  ∃ R : ℕ × ℕ × ℕ → Bool, Computable R ∧
    ∀ e : ℕ, e ∈ S ↔ ∃ x : ℕ, ∀ y : ℕ, R (e, x, y) = true

/-- `ComputesDoubleJump H`: every Σ⁰₂ set is computable from `H`. By Post's theorem this holds
exactly when the double jump ∅′′ is computable from `H`. -/
def ComputesDoubleJump (H : Set ℕ) : Prop :=
  ∀ S : Set ℕ, IsSigma02 S → SetTuringReducible S H

/-- `IsHindmanSolution c H`: `H` is an infinite set of positive integers such that all nonempty
finite sums of distinct elements of `H` get the same color under `c`. -/
def IsHindmanSolution (c : ℕ → Bool) (H : Set ℕ) : Prop :=
  (∀ x ∈ H, 0 < x) ∧ H.Infinite ∧
    ∃ b : Bool, ∀ F : Finset ℕ, F.Nonempty → (↑F : Set ℕ) ⊆ H → c (∑ x ∈ F, x) = b

/-- Positive answer: there is a computable 2-coloring `c` of the positive integers such that
every infinite set `H` of positive integers whose nonempty finite sums of distinct elements all
get the same color computes the double jump ∅′′. -/
theorem main :
    ∃ c : ℕ → Bool, Computable c ∧
      ∀ H : Set ℕ, IsHindmanSolution c H → ComputesDoubleJump H := by
  sorry

end OMA.S_hindman_computable_coloring_double_jump

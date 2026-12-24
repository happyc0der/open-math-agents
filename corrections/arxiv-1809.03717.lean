import Mathlib

/-!
# Countable sofic shifts and countable SFT covers

Ilkka Törmä, *Countable Sofic Shifts with a Periodic Direction*,
https://arxiv.org/abs/1809.03717

The abstract asks whether all multidimensional sofic shifts with countably many
configurations have SFT covers with countably many configurations. `main` states the
positive answer: for every `d ≥ 2`, every sofic shift `Y ⊆ B^(ℤ^d)` over a finite alphabet
`B` that has countably many configurations has a countable SFT cover. A proof of `¬ main`
(a countable sofic shift with no countable SFT cover) answers the question negatively.

Conventions, from Section 2 of the paper: configurations are maps `ℤ^d → A` (here
`Fin d → ℤ`) for a finite alphabet `A`, and `σ^v` is `shift v`, with `(σ^v x) p = x (p + v)`.
A finite pattern is a pair `(D, w)` of a finite set `D ⊆ ℤ^d` and the symbols `w` on `D`
(values of `w` off `D` are ignored); it occurs in `x` at `p` if `σ^p x` agrees with `w` on
`D`. An SFT is the set of configurations in which none of finitely many forbidden finite
patterns occurs. A block code is given by a finite neighborhood `N` and a local rule
`Ψ : A^N → B` through `φ(x)_v = Ψ(σ^v(x)|_N)`. A sofic shift is the image of an SFT under a
block code, and an SFT cover of `Y` is an SFT `X` with a block code mapping `X` onto `Y`.

Status: the paper answers the question negatively (abstract, Example 9 with Corollary 7).
For the orbit closure `Z ⊆ {0,1}^ℤ` of `…000.1101001000 1…`, where the gaps between
consecutive 1s grow by one, the vertically constant shift whose rows lie in `Z` is
countable and sofic for every `d ≥ 2` but has no countable SFT cover.

Correction: the previous `main` stated Lemma 3 of the paper (a uniformly recurrent point
lifts through a factor map to a uniformly recurrent point, periodic when the domain is
countable), a tool used in the proofs rather than the question posed by this problem.
`main` now states that question, with SFTs, block codes and sofic shifts defined as in
Section 2; the definitions `shiftOn` and `UniformlyRecurrent`, used only for Lemma 3,
were removed.
-/

namespace OMA.S_arxiv_1809_03717

open Set Function

/-- The shift by `v` on configurations: `(shift v x) p = x (p + v)`. -/
def shift {d : ℕ} {A : Type*} (v : Fin d → ℤ) (x : (Fin d → ℤ) → A) :
    (Fin d → ℤ) → A := fun p => x (p + v)

/-- The finite pattern `q = (D, w)` occurs in `x` at `p`: `σ^p x` agrees with `w` on `D`. -/
def OccursAt {d : ℕ} {A : Type*} (q : Finset (Fin d → ℤ) × ((Fin d → ℤ) → A))
    (x : (Fin d → ℤ) → A) (p : Fin d → ℤ) : Prop :=
  ∀ u ∈ q.1, shift p x u = q.2 u

/-- `X` is a shift of finite type: the configurations in which no pattern from a finite set
`F` of forbidden finite patterns occurs. -/
def IsSFT {d : ℕ} {A : Type*} (X : Set ((Fin d → ℤ) → A)) : Prop :=
  ∃ F : Finset (Finset (Fin d → ℤ) × ((Fin d → ℤ) → A)),
    X = {x | ∀ q ∈ F, ∀ p, ¬ OccursAt q x p}

/-- `φ` is a block code: there are a finite neighborhood `N` and a local rule `Ψ` with
`φ x v = Ψ (σ^v x restricted to N)` for all `x` and `v`. -/
def IsBlockCode {d : ℕ} {A B : Type*} (φ : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → B)) : Prop :=
  ∃ (N : Finset (Fin d → ℤ)) (Ψ : (N → A) → B), ∀ x v, φ x v = Ψ (fun u => shift v x u)

/-- `Y` is sofic: the image of an SFT over some finite alphabet under a block code. -/
def IsSofic {d : ℕ} {B : Type*} (Y : Set ((Fin d → ℤ) → B)) : Prop :=
  ∃ (A : Type) (_ : Finite A) (X : Set ((Fin d → ℤ) → A))
    (φ : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → B)),
    IsSFT X ∧ IsBlockCode φ ∧ φ '' X = Y

/-- `Y` has a countable SFT cover: an SFT `X` over some finite alphabet with countably many
configurations and a block code mapping `X` onto `Y`. -/
def HasCountableSFTCover {d : ℕ} {B : Type*} (Y : Set ((Fin d → ℤ) → B)) : Prop :=
  ∃ (A : Type) (_ : Finite A) (X : Set ((Fin d → ℤ) → A))
    (φ : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → B)),
    IsSFT X ∧ X.Countable ∧ IsBlockCode φ ∧ φ '' X = Y

/-- Every multidimensional sofic shift with countably many configurations has an SFT cover
with countably many configurations. -/
theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (B : Type) [Finite B] (Y : Set ((Fin d → ℤ) → B)),
      IsSofic Y → Y.Countable → HasCountableSFTCover Y := by
  sorry

end OMA.S_arxiv_1809_03717

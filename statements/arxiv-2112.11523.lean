import Mathlib

/-!
# Extension, separation and isomorphic reverse isoperimetry

Source: https://arxiv.org/abs/2112.11523
-- Credit: @max-otc

Claim (Conjecture 9 of the source, isomorphic reverse isoperimetry, the conjecture announced in
the abstract): there is a universal constant `c > 0` such that for every `n ≥ 1` and every
origin-symmetric convex body `K ⊆ ℝ^n` there exist a linear transformation `S ∈ SL_n(ℝ)` and an
origin-symmetric convex body `L ⊆ ℝ^n` with `cSK ⊆ L ⊆ SK` and `iq(L) ≲ √n`, where
`iq(L) = vol_{n-1}(∂L) / vol_n(L)^((n-1)/n)` is the isoperimetric quotient (equation (11) of the
source) and `≲` hides a universal constant (footnote 2 of the source). Origin-symmetric convex
bodies are the unit balls of norms on `ℝ^n`, and the source restates the conjecture as: every
`n`-dimensional normed space is at Banach-Mazur distance `O(1)` from a normed space whose unit ball
has isoperimetric quotient `O(√n)`.

Correction: the earlier version stated Theorem 1 of the source, `e(X) ≥ dim(X)^c` for the
Lipschitz extension modulus `e`, which the source proves (Theorem 13, Section 2.1), while the
problem asks for the conjecture on isomorphic reverse isoperimetry that the source formulates,
which is its Conjecture 9. So `main` now states Conjecture 9, with definitions of origin-symmetric
convex bodies and of the isoperimetric quotient, and the definition `extModulus` of `e(M)`, which
the conjecture does not involve, is removed.

Conventions: `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, with its standard Euclidean structure as in
Section 1.2 of the source. A convex body is a compact convex set with nonempty interior, and it is
origin-symmetric if `-x ∈ K` whenever `x ∈ K`. `SL_n(ℝ)` is the set of linear maps `ℝ^n → ℝ^n` of
determinant `1`, `SK` is `S '' K` and `cSK` is `c • (S '' K)`. `vol_n` is Lebesgue measure
`volume`, `∂L` is `frontier L`, and `vol_{n-1}` is, as in Section 1.2 of the source, the
`(n-1)`-dimensional Hausdorff measure with its usual normalization, which is Mathlib's
`euclideanHausdorffMeasure (n - 1)`: the measure `hausdorffMeasure (n - 1)` rescaled to agree with
Lebesgue measure on `(n-1)`-dimensional Euclidean space, and invariant under isometries. Measures
and `iq` take values in `ℝ≥0∞`, and `iq(L) ≲ √n` reads `iq(L) ≤ C √n` for a universal constant
`C > 0`.
-/

namespace OMA.S_arxiv_2112_11523

open MeasureTheory
open scoped Pointwise

/-- An origin-symmetric convex body in `ℝ^n`: a compact convex set with nonempty interior that
contains `-x` whenever it contains `x`. -/
def IsSymmetricConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

/-- The isoperimetric quotient `iq(K) = vol_{n-1}(∂K) / vol_n(K)^((n-1)/n)` of `K ⊆ ℝ^n`
(equation (11) of the source): `vol_{n-1}(∂K)` is the normalized `(n-1)`-dimensional Hausdorff
measure `euclideanHausdorffMeasure (n - 1)` of the boundary `frontier K`, and `vol_n` is Lebesgue
measure. -/
noncomputable def isoperimetricQuotient {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ENNReal :=
  Measure.euclideanHausdorffMeasure (n - 1) (frontier K) / volume K ^ (((n : ℝ) - 1) / n)

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsSymmetricConvexBody K →
        ∃ (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
          (L : Set (EuclideanSpace ℝ (Fin n))),
          LinearMap.det S = 1 ∧ IsSymmetricConvexBody L ∧
            c • (S '' K) ⊆ L ∧ L ⊆ S '' K ∧
            isoperimetricQuotient L ≤ ENNReal.ofReal (C * Real.sqrt n) := by
  sorry

end OMA.S_arxiv_2112_11523

import Mathlib

/-!
# Two-sided Simes inequality for all Gaussian correlations

Problem: https://lefttosolve.com/p/g-two-sided-simes
Source: X. Zhang, Exact Simes inequalities for two-sided Gaussian tests, arXiv:2611.02513
(https://arxiv.org/abs/2611.02513), Section 1, display (1.1) and the sentences around it.
Credit: @happyc0der

## The claim

Site statement: let X be a centred Gaussian vector in R^m with unit variances and any correlation
matrix; let p_i be the two-sided p-values and p_(1) <= ... <= p_(m) their order. Prove (or refute)
that P(p_(k) <= k * alpha / m for some k) <= alpha for all m >= 4 and 0 < alpha < 1.

Source, Section 1: let Z = (Z_1, ..., Z_m) ~ N_m(0, Sigma), where m is the number of tests and
Sigma is a positive semidefinite correlation matrix. The two-sided p-values are
P_i = 2 * Phibar(|Z_i|), where Phibar = 1 - Phi is the standard normal survival function. Write
P_(1) <= ... <= P_(m) for their ordered values. The rejection probability at level alpha is
F_Sigma(alpha) = P(P_(k) <= k * alpha / m for some 1 <= k <= m), 0 < alpha < 1 (display (1.1)).
We ask whether the test controls type I error at the nominal level, that is, whether
F_Sigma(alpha) <= alpha for every m, alpha, and Sigma. Singular covariance matrices are allowed.
The abstract says that this remains open for arbitrary covariance.

## What main asserts

main asserts the yes answer (validity of the Simes test): for every m >= 4, every m x m real
correlation matrix R and every 0 < alpha < 1, if X ~ N(0, R) then the probability that some k in
{1, ..., m} has p_(k) <= k * alpha / m is at most alpha. This is the conjectured direction: the
source (Section 7) cites Chi et al. (2025, Remark 11), who call this inequality a well-known
conjecture, and a related conjecture of Laeuter (2013, for two-sided F or beta tests on normal
data, based on simulations) reported by Bodnar and Dickhaus (2017). A proof of the negation of main
(one m >= 4, one R and one alpha with rejection probability above alpha) answers no.

## Modelling choices

* The Gaussian vector is given by its law: multivariateGaussian 0 R is Mathlib's centred Gaussian
  measure on EuclideanSpace R (Fin m) with covariance matrix R (the image of the standard Gaussian
  measure under the matrix square root CFC.sqrt R). For positive semidefinite R its coordinate
  covariances are R i j (covariance_eval_multivariateGaussian) and coordinate i has law
  gaussianReal 0 (R i i), so unit variances give N(0, 1) marginals. Any random vector with law
  N(0, R) has the same rejection probability, so nothing is lost by working with the law.
* Correlation matrix: R.PosSemidef (Mathlib's notion; it includes symmetry, since R is real
  Hermitian) and R i i = 1 for every i. Singular R are included, as in the source.
* Two-sided p-value: pval z = 2 * (1 - Phi(|z|)), with Phi = cdf (gaussianReal 0 1) the standard
  normal distribution function. This is the source's 2 * Phibar(|Z_i|); equivalently pval z is the
  probability that |Z| >= |z| for Z ~ N(0, 1).
* Simes rejection: SimesRejects m alpha p holds iff some k in {1, ..., m} has at least k of the
  values p i at or below k * alpha / m. For the sorted values p_(1) <= ... <= p_(m) (ties allowed),
  p_(k) <= t holds iff at least k of the p i are <= t, so this is exactly the event
  p_(k) <= k * alpha / m for some 1 <= k <= m of display (1.1); the source writes its m = 3 case in
  this counting form, display (3.1). Thresholds are the real numbers k * alpha / m, and the
  inequalities are non-strict, as in (1.1).
* The probability of the (Borel) rejection event is the measure value in ENNReal, compared with
  ENNReal.ofReal alpha.
* Ranges: m >= 4 and 0 < alpha < 1 (strict), as in the site statement. The source asks for every m;
  the site leaves out m <= 3 because those cases are known: m = 1 holds with equality, m = 2 is
  classical (Samuel-Cahn 1996; also MTP2 and Sarkar 1998), and m = 3 is claimed at every level in
  (0, 1) by the computer-assisted Hexagon paper 2612.02717 (W. Meng, 16 Dec 2026), which is not an
  arXiv number.

## Status

Open (source abstract and Section 8: the general Simes inequality for two-sided Gaussian tests
remains open). Known: the source proves validity for each fixed m at every level 0 < alpha <= a_m,
uniformly over all correlation matrices, with an unspecified a_m > 0 (Theorem 2.1); for m = 3 at
alpha = 1/20 and on an explicit interval around it (Theorem 3.1, Corollary 3.2); and, for any
fixed a < 1, for all m above a threshold and all 0 < alpha <= a when the correlation graph has
bounded degree or the statistics form independent blocks of slowly growing size (Theorems 5.2 and
6.1). Independent groups of identical p-values give equality at every level, and at small levels
they are the only equality cases (Theorem 2.1). Positive-dependence conditions (PRDS, MTP2) also
give validity (Sarkar 1998, Benjamini and Yekutieli 2001).
-/

namespace OMA.S_g_two_sided_simes

open MeasureTheory ProbabilityTheory

/-- Two-sided p-value of a standard normal test statistic `z`: `2 * (1 - Φ(|z|))`, where
`Φ = cdf (gaussianReal 0 1)` is the standard normal distribution function. Equivalently, the
probability that `|Z| ≥ |z|` for `Z ~ N(0, 1)`. -/
noncomputable def pval (z : ℝ) : ℝ :=
  2 * (1 - cdf (gaussianReal 0 1) |z|)

/-- The Simes test at level `α` rejects on the p-values `p : Fin m → ℝ` iff for some
`k ∈ {1, …, m}` at least `k` of the values `p i` are `≤ k * α / m`; equivalently, the `k`-th
smallest p-value `p_(k)` satisfies `p_(k) ≤ k * α / m` for some `1 ≤ k ≤ m`. -/
def SimesRejects (m : ℕ) (α : ℝ) (p : Fin m → ℝ) : Prop :=
  ∃ k ∈ Finset.Icc 1 m, k ≤ (Finset.univ.filter fun i => p i ≤ (k : ℝ) * α / m).card

/-- Two-sided Simes inequality for every Gaussian correlation (m ≥ 4): if `X ~ N(0, R)` for an
`m × m` correlation matrix `R` (positive semidefinite, unit diagonal, possibly singular) and
`0 < α < 1`, then the Simes test at level `α` on the two-sided p-values `pval (X i)` rejects
with probability at most `α`. -/
theorem main : ∀ m : ℕ, 4 ≤ m → ∀ R : Matrix (Fin m) (Fin m) ℝ, R.PosSemidef →
    (∀ i, R i i = 1) → ∀ α : ℝ, 0 < α → α < 1 →
      multivariateGaussian 0 R {x | SimesRejects m α fun i => pval (x i)} ≤ ENNReal.ofReal α := by
  sorry

end OMA.S_g_two_sided_simes

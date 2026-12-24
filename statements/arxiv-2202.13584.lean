import Mathlib

/-!
# Fractional integration with singularity on the light-cone (Theorem One)

Source: https://arxiv.org/abs/2202.13584 (Zipeng Wang), version v5 of 20 Apr 2023,
Theorem One with (1.1), (1.2), (1.4) and (1.5). Credit: @happyc0der

## The claim (quoted from v5, in the notation of the source)

Let n ≥ 2 and α ∈ ℂ. Denote λ(α) = (n+1)/2 - δ(α), δ(α) = ((n+1)/(2n)) α.
Λ^α is the distribution defined by analytic continuation from
Re λ(α) < 1, Λ^α(x,t) = Γ^{-1}(1 - λ(α)) (1/(t² - |x|²))_+^{λ(α)}, where Γ is the Gamma function.

Theorem One. Let Λ^α defined by analytic continuation from (1.2) for 0 < α < n. We have
‖f ∗ Λ^α‖_{L^q(ℝ^{n+1})} ≤ B_{p q} ‖f‖_{L^p(ℝ^{n+1})}, 1 < p < q < ∞, if
α/n = 1/p - 1/q and (n-1)/(2n) + ((n+1)/(2n))(α/n) < 1/p < (n+1)/(2n) + ((n-1)/(2n))(α/n).

The kernel lives on both nappes of the light cone: by (3.3) and (3.4) of the source, for
Re λ(α) < 1,
f ∗ Λ^α(x,t) = Γ^{-1}(1 - λ(α)) ∬_{|u|<|r|} f(x-u, t-r) (1/(r² - |u|²))^{λ(α)} du dr.

## Status

* The source says that Theorem One was proved for n/(n+1) ≤ α < n by Oberlin (Duke Math. J. 59
  (1989), 747-757) and was left open for 0 < α < n/(n+1). (In the TeX source the fraction is
  n over n+1; a plain-text extraction of the PDF can make it look like (n+1)/n.) This agrees
  with Cho, Kim, Lee and Shim (Hokkaido Univ. preprint 684, 2005), who state Oberlin's range as
  -n/2 ≤ Re z ≤ 0 for the forward kernel (t² - |x|²)_+^z / Γ(z+1), z = -λ(α), and remark that
  interpolation with the L² bound at Re λ = (n+1)/2 gives the estimate whenever p < 2 < q.
* Wang's proof (arXiv v1 to v5) was withdrawn in v6 (25 Nov 2025): a gap in the proof given in
  section 6 cannot be filled.
* A new preprint of the same author with the same title, arXiv 2611.20032 (v2, 23 Nov 2026),
  states Theorem One together with its converse, for Schwartz functions f, and claims a new
  proof; it has not been refereed. Sawyer and Shuang, arXiv 2612.35318 (Dec 2026), recall
  Oberlin's theorem for the forward cone for the orders 1/2 ≤ δ(α) < (n+1)/2, that is
  n/(n+1) ≤ α < n, and cite the 2026 preprint as announcing the remaining orders; their own
  results on the light cone in ℝ^{n+1}, n ≥ 2, are mixed-norm bounds for orders δ(α) ≥ 1/2, so
  they do not settle 0 < α < n/(n+1).

## Modelling choices

* ℝ^{n+1} = ℝ^n_x × ℝ_t is `ST n = EuclideanSpace ℝ (Fin n) × ℝ` with the product Lebesgue
  measure, and |x| is the Euclidean norm.
* `coneKernel n z` is K_z(x,t) = Γ(1 - z)⁻¹ (t² - |x|²)^{-z} on |x| < |t| (both nappes) and 0
  elsewhere, with the principal complex power of a positive real. It is locally integrable for
  Re z < 1, so for a test function f the integral `coneConv n f z w` = ∫ f(w - y) K_z(y) dy
  converges absolutely there. Λ^α is K_z continued to z = λ(α).
* The analytic continuation is modelled pointwise. `IsConeContinuation n f F` says: for every
  point w, `F w` is holomorphic on the half-plane Re z < (n+1)/2 and equals `coneConv n f z w`
  for Re z < 1. By the identity theorem `F w` is then unique on that half-plane, and
  0 < λ(α) < (n+1)/2 for 0 < α < n, so `F w (lam n α)` is (f ∗ Λ^α)(w). Such an F exists for
  every test function: with P = t² - |x|², Q_μ = P_+^μ / Γ(μ+1) and □ = ∂_t² - Δ_x one has
  □ Q_{μ+1} = 4 (μ + (n+1)/2) Q_μ, which continues ⟨Q_μ, φ⟩ holomorphically to
  Re μ > -(n+1)/2 (Gelfand and Shilov, Generalized Functions I, ch. III §2); here μ = -z. So the
  existential quantifier over F in `main` adds no condition. At an integer λ(α), where
  Γ(1 - λ(α))⁻¹ = 0, the value is that of the continued kernel, which is supported on the cone.
* Test functions are complex-valued, smooth and compactly supported. The source does not name the
  class (the 2026 version uses Schwartz functions); the two versions are equivalent, since
  cut-offs f_k → f in the Schwartz topology give f_k ∗ Λ^α → f ∗ Λ^α pointwise (Λ^α is
  tempered) and Fatou's lemma transfers the bound.
* The constant B depends only on n, α, p, q (it is chosen before f); norms are `eLpNorm` for
  the Lebesgue measure. q is real, so q < ∞; a negative B would only strengthen the claim.
* `main` states Theorem One on its full range 0 < α < n, as the source does; the open part is
  0 < α < n/(n+1). Only the sufficiency direction is stated, which is the claim of the source
  (the necessity of (1.5) is known, see section 3 of Oberlin).
-/

namespace OMA.S_arxiv_2202_13584

open MeasureTheory
open scoped ContDiff

/-- Space-time ℝ^{n+1} = ℝ^n_x × ℝ_t; a point is (x, t). -/
abbrev ST (n : ℕ) := EuclideanSpace ℝ (Fin n) × ℝ

/-- λ(α) = (n+1)/2 - δ(α) with δ(α) = ((n+1)/(2n)) α, as in (1.1). -/
noncomputable def lam (n : ℕ) (α : ℝ) : ℝ := ((n : ℝ) + 1) / 2 - ((n : ℝ) + 1) / (2 * n) * α

/-- The kernel K_z(x,t) = Γ(1 - z)⁻¹ (t² - |x|²)^{-z} on both nappes |x| < |t| of the light
cone, and 0 elsewhere. For Re z < 1 this is the locally integrable function (1.2) with
λ(α) = z. -/
noncomputable def coneKernel (n : ℕ) (z : ℂ) (y : ST n) : ℂ :=
  if ‖y.1‖ ^ 2 < y.2 ^ 2 then
    (Complex.Gamma (1 - z))⁻¹ * (((y.2 ^ 2 - ‖y.1‖ ^ 2 : ℝ) : ℂ) ^ (-z))
  else 0

/-- (f ∗ K_z)(w) = ∫ f(w - y) K_z(y) dy; for a test function f and Re z < 1 the integral
converges absolutely. -/
noncomputable def coneConv (n : ℕ) (f : ST n → ℂ) (z : ℂ) (w : ST n) : ℂ :=
  ∫ y, f (w - y) * coneKernel n z y

/-- For every point w, `F w` is holomorphic on the half-plane Re z < (n+1)/2 and agrees with
z ↦ (f ∗ K_z)(w) for Re z < 1: the analytic continuation that defines f ∗ Λ^α. By the identity
theorem `F w` is unique on the half-plane. -/
def IsConeContinuation (n : ℕ) (f : ST n → ℂ) (F : ST n → ℂ → ℂ) : Prop :=
  (∀ w, DifferentiableOn ℂ (F w) {z : ℂ | z.re < ((n : ℝ) + 1) / 2}) ∧
  (∀ w z, z.re < 1 → F w z = coneConv n f z w)

/-- Theorem One of arXiv 2202.13584: for n ≥ 2, 0 < α < n and 1 < p < q < ∞ with
α/n = 1/p - 1/q and (n-1)/(2n) + ((n+1)/(2n))(α/n) < 1/p < (n+1)/(2n) + ((n-1)/(2n))(α/n),
there is a constant B with ‖f ∗ Λ^α‖_{L^q} ≤ B ‖f‖_{L^p} for every test function f. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ α p q : ℝ, 0 < α → α < n → 1 < p → p < q →
      α / n = 1 / p - 1 / q →
      (n - 1) / (2 * n) + (n + 1) / (2 * n) * (α / n) < 1 / p →
      1 / p < (n + 1) / (2 * n) + (n - 1) / (2 * n) * (α / n) →
      ∃ B : ℝ, ∀ f : ST n → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∃ F : ST n → ℂ → ℂ, IsConeContinuation n f F ∧
          eLpNorm (fun w => F w (lam n α)) (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_arxiv_2202_13584

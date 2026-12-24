import Mathlib

/-!
# Global regularity for the supercritical dissipative SQG equation

Source: https://arxiv.org/abs/2105.00737, abstract and Section 1 of
*Quasi-stationary solutions of the surface quasi-geostrophic equation*, by Zhi-Min Chen.

The paper considers the surface quasi-geostrophic equation (1),
`∂_t θ + u · ∇θ + κ (-Δ)^α θ = 0` with `u = (∂_y, -∂_x) (-Δ)^(-1/2) θ` and `κ > 0`,
`2π`-periodic in space on `T² = [0, 2π) × [0, 2π)`. As the paper recalls, global solutions
exist for `1/2 < α < 1` (Constantin and Wu) and `α = 1/2` (Kiselev, Nazarov and Volberg). Its
abstract says that in the supercritical case `0 ≤ α < 1/2` the existence of large global
regular solutions remains open, and its explicit solutions (Theorem 2.1) do not settle this.
`main` states the affirmative answer: for every `0 ≤ α < 1/2`, every `κ > 0` and every smooth
`2π`-periodic initial datum `θ₀`, of any size, there is a global smooth solution with
`θ(0) = θ₀`. A disproof would give `α`, `κ` and a smooth datum with no global smooth solution.

Correction. The previous `main` was the double-series cancellation `u · ∇θ = 0` from the proof
of Theorem 2.1 for the explicit solutions (4). Its two series agree term by term after
reordering factors, so it was provable by `ring`; it had no initial datum, no solution of (1)
and no global regularity, and it allowed `1/2 ≤ α < 1`. `main` now states the open question of
the abstract, and `modeDerivative` and `interaction`, which only served that cancellation, are
removed.

Conventions.
* Functions on `T²` are functions `ℝ × ℝ → ℝ` that are `2π`-periodic in each variable
  (`IsPeriodic`), as in the paper. The question is also open on `ℝ²`; the torus is the paper's
  own setting.
* `torusCoeff f k = (2π)⁻² ∫_{[0,2π]²} f(x, y) e^{-i(k₁x + k₂y)} dx dy` for `k ∈ ℤ²`, and
  `torusMultiplier σ f` is the real part of `∑_{k ∈ ℤ²} σ(k) f̂(k) e^{i(k₁x + k₂y)}`. For smooth
  `f` the coefficients decay faster than any power of `|k|`, so with the polynomially bounded
  symbols below the series converge absolutely. These symbols satisfy `σ(-k) = conj σ(k)`, so
  the series is real and taking the real part loses nothing.
* `(-Δ)^α` has symbol `|k|^(2α) = (k₁² + k₂²)^α` (`Real.rpow`). At `k = 0` this is `0` for
  `α > 0` and `1` for `α = 0`, so `(-Δ)^0` is the identity and `α = 0` gives the damped
  equation `∂_t θ + u · ∇θ + κ θ = 0`.
* `u = (∂_y, -∂_x) (-Δ)^(-1/2) θ` has symbols `i k₂ / |k|` and `-i k₁ / |k|`, both `0` at
  `k = 0` (`∂_x` and `∂_y` kill the constant mode; Lean has `x / 0 = 0`). This is
  `R^⊥ θ = (-R₂ θ, R₁ θ)` for the Riesz transforms `R_j` with symbol `-i k_j / |k|`. No
  mean-zero condition is put on `θ₀`, since the constant mode does not enter `u`.
* A global smooth solution (`IsGlobalSmoothSolution`) is `θ : ℝ → ℝ × ℝ → ℝ` that is `C^∞`
  jointly in `(t, x, y)` on `[0, ∞) × ℝ²` (one-sided at `t = 0`), `2π`-periodic in space for
  every `t ≥ 0`, equal to `θ₀` at `t = 0`, and solves (1) at every point with `t > 0`; partial
  derivatives are `deriv` of the one-variable restrictions. Values at `t < 0` play no role.
  Here `∞` is `C^∞` smoothness, not analyticity.
-/

namespace OMA.S_arxiv_2105_00737

open MeasureTheory
open scoped ContDiff

/-- `f` is `2π`-periodic in each variable, i.e. a function on `T² = [0, 2π) × [0, 2π)`. -/
def IsPeriodic (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + 2 * Real.pi, y) = f (x, y) ∧ f (x, y + 2 * Real.pi) = f (x, y)

/-- The Fourier mode `e^{i(k₁x + k₂y)}`. -/
noncomputable def wave (k : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k.1 : ℂ) * p.1 + (k.2 : ℂ) * p.2))

/-- The Fourier coefficient `f̂(k) = (2π)⁻² ∫_{[0,2π]²} f(x, y) e^{-i(k₁x + k₂y)} dx dy`. -/
noncomputable def torusCoeff (f : ℝ × ℝ → ℝ) (k : ℤ × ℤ) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ p in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (f p : ℂ) * Complex.exp (-(Complex.I * ((k.1 : ℂ) * p.1 + (k.2 : ℂ) * p.2)))

/-- The Fourier multiplier with symbol `σ` applied to `f`: the real part of
`∑_{k ∈ ℤ²} σ(k) f̂(k) e^{i(k₁x + k₂y)}`. -/
noncomputable def torusMultiplier (σ : ℤ × ℤ → ℂ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∑' k : ℤ × ℤ, σ k * torusCoeff f k * wave k p).re

/-- `|k|² = k₁² + k₂²`. -/
def freqSq (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

/-- `(-Δ)^α f`: the multiplier with symbol `|k|^(2α) = (k₁² + k₂²)^α`. -/
noncomputable def fracLaplacian (α : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  torusMultiplier (fun k => ((freqSq k ^ α : ℝ) : ℂ)) f

/-- The first velocity component `∂_y (-Δ)^(-1/2) θ`: symbol `i k₂ / |k|`, `0` at `k = 0`. -/
noncomputable def velocityX (θ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  torusMultiplier (fun k => Complex.I * (k.2 : ℂ) / (Real.sqrt (freqSq k) : ℂ)) θ

/-- The second velocity component `-∂_x (-Δ)^(-1/2) θ`: symbol `-i k₁ / |k|`, `0` at
`k = 0`. -/
noncomputable def velocityY (θ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  torusMultiplier (fun k => -(Complex.I * (k.1 : ℂ)) / (Real.sqrt (freqSq k) : ℂ)) θ

/-- `θ` is a global smooth solution of (1) with initial datum `θ₀`: `C^∞` in `(t, x, y)` on
`[0, ∞) × ℝ²`, `2π`-periodic in space for `t ≥ 0`, `θ 0 = θ₀`, and
`∂_t θ + u · ∇θ + κ (-Δ)^α θ = 0` at every point with `t > 0`. -/
def IsGlobalSmoothSolution (α κ : ℝ) (θ₀ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => θ q.1 q.2)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t → IsPeriodic (θ t)) ∧
    θ 0 = θ₀ ∧
    ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
      deriv (fun s => θ s (x, y)) t +
        velocityX (θ t) (x, y) * deriv (fun x' => θ t (x', y)) x +
        velocityY (θ t) (x, y) * deriv (fun y' => θ t (x, y')) y +
        κ * fracLaplacian α (θ t) (x, y) = 0

/-- Global regularity for the supercritical dissipative SQG equation, open by the abstract of
arXiv:2105.00737: for `0 ≤ α < 1/2` and `κ > 0`, every smooth `2π`-periodic initial datum, of
any size, has a global smooth solution. -/
theorem main :
    ∀ α κ : ℝ, 0 ≤ α → α < 1 / 2 → 0 < κ →
      ∀ θ₀ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ₀ → IsPeriodic θ₀ →
        ∃ θ : ℝ → ℝ × ℝ → ℝ, IsGlobalSmoothSolution α κ θ₀ θ := by
  sorry

end OMA.S_arxiv_2105_00737

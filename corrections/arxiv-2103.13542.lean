import Mathlib

/-!
# Moments of the Hurwitz zeta function on the critical line

Source: https://arxiv.org/abs/2103.13542

Anurag Sahay, *Moments of the Hurwitz zeta function on the critical line*
(Math. Proc. Cambridge Philos. Soc.; arXiv v3). For `0 < α ≤ 1` the paper defines
`M_k(T; α) = ∫_T^{2T} |ζ(1/2 + it, α)|^{2k} dt` (its equation (1)), so `M_k(T; 1) = M_k(T)`.
The question: let `α` be rational with `0 < α ≤ 1` and let `k ≥ 1` be an integer. Prove or
disprove that `M_k(T; α) ~ c_k(α) T (log T)^{k²}` as `T → ∞`, with the constant `c_k(α)`
predicted in the paper (its equation (7)).

Correction. The previous `main` was the paper's Conjecture 1.1: every real `k > 0`, and only
some constant `c > 0`. The question asks about integers `k ≥ 1` and the predicted constant,
and the two claims are logically independent: the asymptotic could hold with a different
constant, and a failure at a non-integer `k` says nothing about the question. `main` now takes
`k : ℕ` with `1 ≤ k` and the explicit constant `hurwitzMomentConst k α` of equation (7).
`hurwitzMoment` is unchanged.

## The predicted constant

* Equation (7) (Theorem 1.8): for `α = a/q` in lowest terms (`(a, q) = 1`, `1 ≤ a ≤ q`),
  `c_k(a/q) = c_k q^k φ(q)^{1-2k} ∏_{p ∣ q} (∑_{m ≥ 0} binom(m+k-1, k-1)² p^{-m})⁻¹`,
  where `c_k = c_k(1)` is the constant for the moments of `ζ(s)`. Here `q = α.den`, `φ` is
  `Nat.totient`, and `localSum k x = ∑_{m ≥ 0} binom(m+k-1, k-1)² x^m`. The coefficient
  `binom(m+k-1, k-1)` is the divisor function `d_k(p^m)`.
* `c_k` is the value the paper computes for it: Theorem 1.7 with `q = 1`, which Section 6.2
  uses for `c_k` and Section 6.4 writes out for `k = 2`. This is the Keating–Snaith constant
  `c_k = G(k+1)² / G(2k+1) · ∏_p (1 - 1/p)^{k²} ∑_{m ≥ 0} d_k(p^m)² p^{-m}`, where `G` is the
  Barnes G-function, and `zetaMomentConst k` is this formula. For an integer `n ≥ 0`,
  `G(n+1) = 0! 1! ⋯ (n-1)!`, which is `barnesGSucc n`. So `G(k+1)²/G(2k+1)` is `1`, `1/12`,
  `1/8640` for `k = 1, 2, 3`, and `c_1 = 1`, `c_2 = 1/(2π²)`.
* The Euler product converges absolutely: the coefficient of `p^{-1}` in the local sum is
  `k²`, so each factor is `1 + O(p^{-2})`. Each local sum converges because its coefficients
  grow polynomially in `m`. So the `tsum` and `tprod` are the genuine values, and every factor
  of `hurwitzMomentConst k α` is positive.
* Checks: `hurwitzMomentConst 1 α = 1` for every `α` (Rane's theorem, `c_1(α) = 1`). For
  `k = 2`, (7) gives `c_2(a/q) = (2π² q)⁻¹ ∏_{p ∣ q} (1 - 1/(p+1))`, the constant of
  Theorem 1.2.

## The Hurwitz zeta function in Mathlib

* The paper: for `0 < α ≤ 1` and `Re s > 1`, `ζ(s, α) = ∑_{n ≥ 0} (n + α)^{-s}`, continued
  meromorphically to `ℂ` with a single simple pole at `s = 1`.
* Mathlib (`Mathlib/NumberTheory/LSeries/HurwitzZeta.lean`):
  `HurwitzZeta.hurwitzZeta : UnitAddCircle → ℂ → ℂ`, defined as
  `hurwitzZetaEven a s + hurwitzZetaOdd a s`, so it is `1`-periodic in the real parameter.
  - `hasSum_hurwitzZeta_of_one_lt_re`: for real `a ∈ [0, 1]` and `1 < Re s`, the series
    `∑_{n : ℕ} 1 / (n + a)^s` has sum `hurwitzZeta a s` (principal complex power, which for
    the positive real base `n + α` is the usual `(n + α)^{-s}`).
  - `differentiableAt_hurwitzZeta`: `hurwitzZeta a` is complex differentiable at every
    `s ≠ 1`.
  By the identity theorem on the connected open set `ℂ \ {1}`, `hurwitzZeta (α : ℝ)` equals the
  paper's `ζ(s, α)` at every `s ≠ 1` for each `α ∈ (0, 1]`. Its value at `s = 1` is a junk
  value, but it is never used: every point `1/2 + it` has real part `1/2`.
* `α = 1` is the class of `0` in `UnitAddCircle`, and `HurwitzZeta.hurwitzZeta_zero` gives
  `hurwitzZeta 0 = riemannZeta`, matching the paper's `ζ(s, 1) = ζ(s)`.

## The moment

`hurwitzMoment k α T = ∫ t in T..2T, ‖hurwitzZeta α (1/2 + t i)‖ ^ (2k)`, with the real power
`Real.rpow`. `main` uses it at the cast of `k : ℕ`, where `x ^ ((2k : ℕ) : ℝ) = x ^ (2k)`.
* The integrand is continuous in `t`: `hurwitzZeta α` is differentiable off `s = 1`, the
  line `t ↦ 1/2 + t i` never meets `1`, and `x ↦ x ^ (2k)` is continuous. So the integrand is
  interval integrable on every compact interval, and the Bochner integral is the genuine
  integral, not Mathlib's `0` junk value.
* Along `T → ∞` we have `T ≤ 2T`, so the oriented interval integral is the integral over
  `(T, 2T]`, which is the paper's `∫_T^{2T}`.

## The asymptotic

* `~` is `Asymptotics.IsEquivalent Filter.atTop`: the difference is `o` of the right side.
  `(log T)^{k²}` is the natural-number power. For `T > 1` the right side is positive, since
  `hurwitzMomentConst k α > 0` and `log T > 0`. So `IsEquivalent` is equivalent to
  `M_k(T; α) / (c_k(α) T (log T)^{k²}) → 1`, the meaning of `~` in the question.
* The quantifiers follow the question: every rational `α ∈ (0, 1]` and every integer `k ≥ 1`.
  A disproof is a single pair `(α, k)` for which the asymptotic fails.

## Scope

* Only rational `α` are covered, as in the question. The paper reports, after
  Conjecture 1.1, Heap's remark that the conjecture may fail for irrational `α` when `k ≠ 1`.
* For `α = 1`, `ζ(s, 1) = ζ(s)`, and `main` is the Keating–Snaith moment conjecture for `ζ(s)`
  at integer `k`.
* Known cases: `k = 1` (Rane's theorem, `c_1(α) = 1`) and `k = 2` (Theorem 1.2, from
  Andersson's thesis). Every `k ≥ 3` is open. The paper derives (7) from its Splitting
  Conjecture 1.4 and the random-matrix Conjecture 1.6 (Theorem 1.8), so for `k ≥ 3` the
  constant is a prediction.
-/

namespace OMA.S_arxiv_2103_13542

open Filter

noncomputable def hurwitzMoment (k α T : ℝ) : ℝ :=
  ∫ t in T..(2 * T),
    ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + t * Complex.I)‖ ^ (2 * k)

/-- `G(n + 1) = 0! 1! ⋯ (n - 1)!`, the Barnes G-function at the positive integer `n + 1`. -/
def barnesGSucc (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, j.factorial

/-- The local sum `∑_{m ≥ 0} binom(m + k - 1, k - 1)² x^m` of equation (7), used at `x = 1/p`.
The coefficient `binom(m + k - 1, k - 1)` is the divisor function `d_k(p^m)`. -/
noncomputable def localSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + k - 1).choose (k - 1) : ℝ) ^ 2 * x ^ m

/-- The constant `c_k = c_k(1)` for the moments of `ζ(s)`, as computed in the paper (the
Keating–Snaith value): `G(k+1)² / G(2k+1) · ∏_p (1 - 1/p)^{k²} ∑_{m ≥ 0} d_k(p^m)² p^{-m}`. -/
noncomputable def zetaMomentConst (k : ℕ) : ℝ :=
  ((barnesGSucc k : ℝ) ^ 2 / (barnesGSucc (2 * k) : ℝ)) *
    ∏' p : Nat.Primes, ((1 - (p : ℝ)⁻¹) ^ (k ^ 2) * localSum k (p : ℝ)⁻¹)

/-- The predicted constant, equation (7): with `q = α.den`,
`c_k(α) = c_k q^k φ(q)^{1-2k} ∏_{p ∣ q} (∑_{m ≥ 0} binom(m + k - 1, k - 1)² p^{-m})⁻¹`. -/
noncomputable def hurwitzMomentConst (k : ℕ) (α : ℚ) : ℝ :=
  zetaMomentConst k * ((α.den : ℝ) ^ k / (α.den.totient : ℝ) ^ (2 * k - 1)) *
    ∏ p ∈ α.den.primeFactors, (localSum k (p : ℝ)⁻¹)⁻¹

theorem main :
    ∀ α : ℚ, 0 < α → α ≤ 1 → ∀ k : ℕ, 1 ≤ k →
      Asymptotics.IsEquivalent atTop
        (fun T : ℝ => hurwitzMoment k (α : ℝ) T)
        (fun T : ℝ => hurwitzMomentConst k α * (T * Real.log T ^ (k ^ 2))) := by
  sorry

end OMA.S_arxiv_2103_13542

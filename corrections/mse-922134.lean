import Mathlib

/-!
# Asymptotic relation $\gamma_{\lfloor \log \Gamma(x) \rfloor} \sim 2\pi x$

Source: https://math.stackexchange.com/questions/922134/is-it-true-that-gamma-lfloor-log-gammax-rfloor-sim-2-pi-x
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Let $\gamma_n$ denote the imaginary part of the $n$-th nontrivial zero of the Riemann zeta
function in the upper half-plane, the zeros being ordered by imaginary part and counted with
multiplicity. Is it true that
$$\gamma_{\lfloor \log \Gamma(x) \rfloor} \sim 2 \pi x \qquad (x \to \infty)?$$

Correction: the previous version enumerated the distinct heights of zeros strictly increasingly,
so a multiple zero, or two zeros at the same height, gave a single term; with that convention the
claim is equivalent to almost all zeros being simple and on the critical line, which is open. The
source means the usual enumeration of the zeros counted with multiplicity, for which the claim
follows from the Riemann-von Mangoldt formula and Stirling's formula, so `IsZetaZeroOrdinates`
now repeats each zero according to its multiplicity.

Conventions:
- `IsZetaZeroOrdinates γ` states that `γ : ℕ → ℝ` is the non-decreasing sequence of imaginary
  parts of the zeros of `riemannZeta` in the critical strip $0 < \operatorname{Re}(s) < 1$ with
  positive imaginary part, each zero `s` listed `analyticOrderAt riemannZeta s` times (its
  multiplicity).
- `γ` is indexed from `0`, so `γ n` is the source's $\gamma_{n+1}$. This does not change the
  statement: $\lfloor \log \Gamma(x) \rfloor$ grows by one when `x` grows by about $1 / \log x$,
  so the shifted and unshifted versions are equivalent.
-/

namespace OMA.S_mse_922134

open Filter Topology

/-- `γ` is the non-decreasing sequence of positive imaginary parts of nontrivial zeros of the
Riemann zeta function, counted with multiplicity: there is a listing `ρ` of points `s` of the
strip `0 < Re s < 1` with `Im s > 0`, with `γ n = Im (ρ n)`, in which each such `s` occurs
exactly `analyticOrderAt riemannZeta s` times (its multiplicity as a zero of `riemannZeta`, and
zero times if `riemannZeta s ≠ 0`). -/
def IsZetaZeroOrdinates (γ : ℕ → ℝ) : Prop :=
  Monotone γ ∧
  ∃ ρ : ℕ → ℂ, (∀ n, (ρ n).im = γ n ∧ 0 < (ρ n).re ∧ (ρ n).re < 1 ∧ 0 < (ρ n).im) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < s.im →
      {n | ρ n = s}.encard = analyticOrderAt riemannZeta s

theorem main :
    ∀ γ : ℕ → ℝ, IsZetaZeroOrdinates γ →
      Tendsto (fun x : ℝ => γ ⌊Real.log (Real.Gamma x)⌋₊ / (2 * Real.pi * x))
        atTop (nhds 1) := by
  sorry

end OMA.S_mse_922134

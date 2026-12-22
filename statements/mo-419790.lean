import Mathlib

/-!
# Proof of an explicit formula for $\pi_0(x)$

Source: https://mathoverflow.net/questions/419790 (asked by Jesse Elliott; no answers)
Credit: @happyc0der

## The source claim (quoted, LaTeX transcribed)

Let π(x) denote the prime counting function and
  π₀(x) = lim_{ε → 0} (π(x+ε) + π(x−ε)) / 2.
I've seen noted in a few references the explicit formula
  π₀(x) = R(x) − Σ_ρ R(x^ρ),   x > 1,
where the sum is over all zeros ρ of the Riemann zeta function (the nontrivial zeros taken in
conjugate pairs and in order of imaginary part), and where
  R(s) = Σ_{n=1}^∞ μ(n)/n · li(s^{1/n}).
[...] I am wondering if someone can help by providing a proof of this explicit formula for π₀(x)
[...], or else supply a reference that proves it.

EDIT: [...] for all x > 1, one has
  π₀(x) = Σ_{n=1}^∞ μ(n)/n · Π₀(x^{1/n})
        = Σ_{n=1}^∞ μ(n)/n · (li(x^{1/n}) − Σ_ρ Ei(ρ log x / n) − log 2)
        = R(x) − Σ_{n=1}^∞ Σ_ρ μ(n)/n · Ei(ρ log x / n),
where we have used the fact that Σ_{n=1}^∞ μ(n)/n = 0, and then the explicit formula for π₀(x)
in question follows provided that the sums over n and ρ above can be interchanged with one
another. Thus, my question is: can the two sums in fact be interchanged with one another?

## Which direction `main` asserts

`main` asserts YES, i.e. the explicit formula itself: for every real x > 1 every series below
converges and π₀(x) = R(x) − Σ_ρ R(x^ρ). A refutation of `main` (one x > 1 at which some series
diverges, or the identity fails) answers the question NO. The other order of summation in the
edit, Σ_n Σ_ρ, is a valid identity (finite Möbius inversion of the Riemann–von Mangoldt formula,
the bracket vanishing once x^{1/n} < 2), so interchanging the two sums is exactly the question
whether the formula holds; the formula is stated directly since it is the title question.
For orientation only: Grobner, arXiv:2609.02713 (v2), gives the formula exactly this meaning
(his (0.1) and (0.2)) and states proofs that, for every x > 1, both the symmetric sums over the
nontrivial zeros and the series over the trivial zeros diverge; if so, `main` is refutable.

## Modelling choices

1. `pi0 x = (#{p ≤ x} + #{p < x}) / 2`. This is the limit in the source: π is right-continuous
   and its left limit at x is #{p < x}. For real x, #{p ≤ x} = `Nat.primeCounting ⌊x⌋₊` and
   #{p < x} = `Nat.primeCounting' ⌈x⌉₊` (`primeCounting' n` counts the primes < n).
2. li(x^{ρ/n}) is read as Ei(ρ log x / n), exactly as the edit writes it (not as li of a
   principal power of x^ρ). `Ei` is given by its standard power series (DLMF §6.6):
   Ei(w) = γ + log w + Σ_{k≥1} w^k / (k · k!), where log w is the real log |w| when w is real
   and the principal complex logarithm otherwise. For w > 0 this is the principal value Ei(w),
   so Ei(log x / n) = li(x^{1/n}); for w < 0 it is the real Ei(w) = li(e^w), 0 < e^w < 1, the
   value needed at the trivial zeros; off the real axis it is the analytic continuation of Ei
   from the positive axis, and Ei(conj w) = conj (Ei w). It agrees with mpmath's ei.
   Convention independence: the other common convention for complex w (integrate e^t / t from
   −∞ along a path avoiding [0, ∞), as in Grobner, arXiv:2609.02713, §1.2) differs from this
   one by the constant −iπ · sign(Im w) off the real axis. For a fixed ρ all the arguments
   ρ log x / n (n ≥ 1) lie on one ray from 0, so the change adds the same constant times μ(n)/n
   to the n-th term of R(x^ρ); since Σ μ(n)/n converges to 0, neither the convergence nor the
   value of R(x^ρ) depends on the convention. The same remark covers using the principal log
   also on the negative real axis.
3. R(x^ρ) := Σ_{n≥1} μ(n)/n · Ei(ρ log x / n) (the source's R(s) at s = x^ρ under reading 2);
   R(x) is the case ρ = 1. These series converge only conditionally (they contain Σ μ(n)/n and
   Σ μ(n) log n / n), so each is written as the limit of its partial sums over n = 1..N, never as
   a `tsum` (which would silently be 0 for a non-summable family). In `main`, `R ρ` names that
   limit for ρ = 1 and for every zero ρ of ζ; limits are unique, so `R` is determined wherever
   it is used.
4. The sum runs over ALL zeros of ζ, as the source says, and as the edit needs: its formula
   Π₀(y) = li(y) − Σ_ρ Ei(ρ log y) − log 2 is the Riemann–von Mangoldt formula only with the
   trivial zeros included, since Σ_{k≥1} Ei(−2k log y) = −∫_y^∞ dt / (t (t² − 1) log t).
   The sum is split as in its usual precise meaning (Grobner, arXiv:2609.02713, equation (0.1)):
   * the trivial zeros −2, −4, −6, … in their natural order: limit `A` of Σ_{k=1}^{K} as K → ∞;
   * the nontrivial zeros by symmetric truncation |Im ρ| ≤ T, T → ∞ through the reals, so that
     conjugate pairs enter together and zeros enter in order of |Im ρ|: limit `B`;
   and Σ_ρ R(x^ρ) := A + B. Each of these limits must exist. (A reading that orders all zeros
   by imaginary part puts every trivial zero first, at height 0, and so also needs `A` to exist.)
5. Zeros are counted with multiplicity, `analyticOrderNatAt riemannZeta ρ`, as in the
   Riemann–von Mangoldt formula the edit starts from. ζ is analytic at every ρ ≠ 1 and not
   identically zero near it, so this is the genuine order of the zero. The trivial zeros are
   simple, so their weight is 1; it is written anyway, for uniformity.
6. `IsNontrivialZero ρ`: ρ ≠ 1, ζ(ρ) = 0, and ρ is not a trivial zero −2(k+1). (Mathlib's value
   ζ(1) = (γ − log 4π)/2 is nonzero anyway.) For each T the set of nontrivial zeros with
   |Im ρ| ≤ T is finite (they lie in the strip 0 < Re ρ < 1, and zeros of ζ are isolated and do
   not accumulate at the pole 1), so the `finsum` is an honest finite sum.
7. The identity is stated in ℂ; R(x), A and B are real whenever they exist.
-/

namespace OMA.S_mo_419790

open Filter Topology
open scoped ArithmeticFunction.Moebius

/-- The averaged prime counting function π₀(x) = (π(x⁺) + π(x⁻)) / 2 = (#{p ≤ x} + #{p < x}) / 2. -/
noncomputable def pi0 (x : ℝ) : ℝ :=
  ((Nat.primeCounting ⌊x⌋₊ : ℝ) + (Nat.primeCounting' ⌈x⌉₊ : ℝ)) / 2

/-- The exponential integral Ei(w) = γ + log w + Σ_{k≥1} w^k / (k · k!), with log w the real
log |w| on the real axis (the principal value Ei for w > 0, the real Ei for w < 0) and the
principal complex logarithm off it. The value at w = 0 is never used. -/
noncomputable def Ei (w : ℂ) : ℂ :=
  (Real.eulerMascheroniConstant : ℂ)
    + (if w.im = 0 then ((Real.log ‖w‖ : ℝ) : ℂ) else Complex.log w)
    + ∑' k : ℕ, w ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((Nat.factorial (k + 1) : ℕ) : ℂ))

/-- The n-th term μ(n)/n · li(x^{ρ/n}) of R(x^ρ), with li(x^{ρ/n}) read as Ei(ρ log x / n). -/
noncomputable def Rterm (x : ℝ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ((μ n : ℤ) : ℂ) / (n : ℂ) * Ei (ρ * (Real.log x : ℂ) / (n : ℂ))

/-- ρ is a nontrivial zero of ζ: a zero other than the trivial zeros −2, −4, −6, …
(and other than 1, which is not a zero of ζ in any case). -/
def IsNontrivialZero (ρ : ℂ) : Prop :=
  ρ ≠ 1 ∧ riemannZeta ρ = 0 ∧ ∀ k : ℕ, ρ ≠ -2 * ((k : ℂ) + 1)

/-- The explicit formula π₀(x) = R(x) − Σ_ρ R(x^ρ) for every real x > 1, every series
converging: `R ρ` is the sum over n of `Rterm x ρ n` (R(x) is `R 1`), `A` the sum over the
trivial zeros in their natural order, `B` the sum over the nontrivial zeros by symmetric height
truncation, zeros counted with multiplicity. -/
theorem main : ∀ x : ℝ, 1 < x →
    ∃ (R : ℂ → ℂ) (A B : ℂ),
      (∀ ρ : ℂ, (ρ = 1 ∨ riemannZeta ρ = 0) →
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, Rterm x ρ n) atTop (𝓝 (R ρ))) ∧
      Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K,
          (analyticOrderNatAt riemannZeta (-2 * (k : ℂ)) : ℂ) * R (-2 * (k : ℂ)))
        atTop (𝓝 A) ∧
      Tendsto (fun T : ℝ => ∑ᶠ (ρ : ℂ) (_ : IsNontrivialZero ρ ∧ |ρ.im| ≤ T),
          (analyticOrderNatAt riemannZeta ρ : ℂ) * R ρ)
        atTop (𝓝 B) ∧
      (pi0 x : ℂ) = R 1 - (A + B) := by
  sorry

end OMA.S_mo_419790

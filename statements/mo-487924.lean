import Mathlib

/-!
# Is there a ‘multiple’ Igusa zeta function?

Source: https://mathoverflow.net/questions/487924
Credit: @happyc0der

Question (Yifeng Huang, MathOverflow 487924). Let `[K : ℚ_p] < ∞`, `R = 𝒪_K`, `π` a uniformizer and
`q = |R/π|`. For a Schwartz–Bruhat function `φ : Kⁿ → ℂ`, a character `χ : R^× → ℂ^×` and
polynomials `f₁, …, f_r ∈ K[x₁, …, x_n]` put
`Z_φ(s₁, …, s_r, χ, f₁, …, f_r) = ∫_{Kⁿ} φ(x) χ(ac(f₁(x)⋯f_r(x))) |f₁(x)|^{s₁} ⋯ |f_r(x)|^{s_r} dx`,
where `ac(z) = π^{-ord_π z} z ∈ R^×`. Question: Is `Z_φ(s₁, …, s_r, χ, f₁, …, f_r)` rational in
`q^{-s₁}, …, q^{-s_r}`, at least in the case where `χ` is trivial?
(For `r = 1` this is Igusa's theorem, recalled in the question.)

`main` asserts the affirmative answer for every continuous character `χ`; specializing `χ := 1`
gives the trivial-character case that the asker would settle for. A disproof of `main` answers no
(for some `χ`, possibly a nontrivial one). The question has no answers on MathOverflow; yes is
the expected answer, since Igusa's argument via an embedded resolution of `f₁⋯f_r` applies.

Modelling choices.
* `K`: Mathlib's `IsNonarchimedeanLocalField K` (topology given by the valuation, locally compact,
  non-discrete) together with `CharZero K`. These are exactly the finite extensions of `ℚ_p`; the
  local fields `𝔽_q((t))` of positive characteristic are excluded, as in the source.
* `R = 𝒪[K]`, the valuation ring. `q K = Nat.card 𝓀[K]`, the size of the residue field (Mathlib
  has `Finite 𝓀[K]` for these fields, so `q K ≥ 2`).
* `|x|` is `normAbs K x`: `0` at `0`, and `q ^ log (e (v x))` otherwise, where `v` is the valuation
  and `e` is the (unique) order isomorphism of the value group with `ℤᵐ⁰`. So `|π| = q⁻¹` for a
  uniformizer, `|u| = 1` for `u ∈ R^×` and `|xy| = |x| |y|`: the normalized absolute value
  `|x| = q^{-ord x}`.
* `π` is a uniformizer in the sense of Mathlib's `Valuation.IsUniformizer` for the valuation of
  `K`. The angular component `ac : K → R^×` is any function with `z = ac(z) · π^k` for some
  integer `k`, for every `z ≠ 0`. This determines `ac(z) = π^{-ord z} z` on `K^×`; `ac 0` is left
  arbitrary and never matters, since where some `f_i(x) = 0` the factor
  `|f_i(x)|^{s_i} = 0^{s_i} = 0` (as `Re s_i > 0`) kills the integrand.
* `χ` is a continuous homomorphism `R^× → ℂ^×` (characters of the profinite group `R^×` are
  continuous in Igusa theory); `χ = 1` is the trivial character.
* `φ` is locally constant with compact support on `Kⁿ = Fin n → K` (product topology): the
  definition of a Schwartz–Bruhat function.
* `dx` is any additive Haar measure `μ` on `Kⁿ`. All of them are proportional, so the answer does
  not depend on the normalization (usually `μ(Rⁿ) = 1`). `K` carries its Borel σ-algebra and `Kⁿ`
  the product one, which is its Borel σ-algebra as `K` is second countable.
* `|f_i(x)|^{s_i}` is the complex power of a nonnegative real number (Mathlib's `cpow`).
* Rational in `q^{-s₁}, …, q^{-s_r}`: there are complex polynomials `P, Q` in `r` variables with
  `Q ≠ 0` and `Q(q^{-s₁}, …, q^{-s_r}) · Z(s) = P(q^{-s₁}, …, q^{-s_r})` for all `s ∈ ℂ^r` with
  every `Re s_i > 0`, the usual domain of `Z` in Igusa theory (there the integral converges
  absolutely and `Z` is holomorphic). As `s ↦ (q^{-s_i})_i` maps this region onto the punctured
  open unit polydisc (because `q ≥ 2`), a nonzero `Q` cannot vanish identically there, and this
  says `Z = P/Q` at `T_i = q^{-s_i}`.
* The `f_i` are arbitrary polynomials, as in the source's system (no nonconstancy condition).
  This is equivalent to requiring them nonconstant: a constant `c ≠ 0` only contributes the
  factor `χ(ac c) q^{-s_i ord c}` (a monomial, possibly with negative exponent, absorbed in `Q`),
  `f_i = 0` gives `Z = 0`, and `r = 0` gives the constant `∫ φ`.
-/

namespace OMA.S_mo_487924

open MeasureTheory ValuativeRel

/-- `q`, the number of elements of the residue field `𝓀[K] = 𝒪[K] / 𝓂[K]`. -/
noncomputable def q (K : Type*) [Field K] [ValuativeRel K] : ℕ :=
  Nat.card 𝓀[K]

open Classical in
/-- The normalized absolute value of the local field `K`: `normAbs K 0 = 0` and, for `x ≠ 0`,
`normAbs K x = q ^ (log (e (v x)))`, where `v` is the valuation of `K` and `e` the order
isomorphism of its value group with `ℤᵐ⁰`; so `normAbs K x = q ^ (- ord x)`. -/
noncomputable def normAbs (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ :=
  if x = 0 then 0
  else (q K : ℝ) ^
    WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x))

/-- The multivariable Igusa zeta function
`Z_φ(s, χ, f) = ∫_{Kⁿ} φ(x) χ(ac(f₁(x)⋯f_r(x))) |f₁(x)|^{s₁} ⋯ |f_r(x)|^{s_r} dμ(x)`. -/
noncomputable def igusaZeta (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] {n r : ℕ} (μ : Measure (Fin n → K))
    (φ : (Fin n → K) → ℂ) (χ : (𝒪[K])ˣ →* ℂˣ) (ac : K → (𝒪[K])ˣ)
    (f : Fin r → MvPolynomial (Fin n) K) (s : Fin r → ℂ) : ℂ :=
  ∫ x, φ x * ((χ (ac (∏ i, MvPolynomial.eval x (f i))) : ℂˣ) : ℂ) *
    ∏ i, ((normAbs K (MvPolynomial.eval x (f i)) : ℝ) : ℂ) ^ (s i) ∂μ

/-- MathOverflow 487924, affirmative answer: for every finite extension `K` of `ℚ_p`, Haar
measure `μ` on `Kⁿ`, Schwartz–Bruhat function `φ`, continuous character `χ` of `R^×`, uniformizer
`π` with its angular component `ac`, and polynomials `f₁, …, f_r`, the multivariable Igusa zeta
function is a rational function of `q^{-s₁}, …, q^{-s_r}` on the region `Re s_i > 0`. -/
theorem main : ∀ (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] [MeasurableSpace K] [BorelSpace K]
    (n r : ℕ) (μ : Measure (Fin n → K)) [μ.IsAddHaarMeasure]
    (φ : (Fin n → K) → ℂ), IsLocallyConstant φ → HasCompactSupport φ →
    ∀ (χ : (𝒪[K])ˣ →* ℂˣ), Continuous χ →
    ∀ (π : K) (ac : K → (𝒪[K])ˣ), (valuation K).IsUniformizer π →
      (∀ z : K, z ≠ 0 → ∃ k : ℤ, z = ((ac z : 𝒪[K]) : K) * π ^ k) →
    ∀ (f : Fin r → MvPolynomial (Fin n) K),
    ∃ P Q : MvPolynomial (Fin r) ℂ, Q ≠ 0 ∧
      ∀ s : Fin r → ℂ, (∀ i, 0 < (s i).re) →
        MvPolynomial.eval (fun i => (q K : ℂ) ^ (-s i)) Q * igusaZeta K μ φ χ ac f s =
          MvPolynomial.eval (fun i => (q K : ℂ) ^ (-s i)) P := by
  sorry

end OMA.S_mo_487924

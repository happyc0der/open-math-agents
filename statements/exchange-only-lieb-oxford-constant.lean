import Mathlib

/-!
# Is one electron the worst case for the exchange-energy Lieb–Oxford bound?

Source: the Left to Solve problem exchange-only-lieb-oxford-constant, built on
Ye Li, Nearly Tight Lieb–Oxford Bound on the Exchange Energy, arXiv:2612.19596 (2026),
and on the conjecture of Perdew, Ruzsinszky, Sun and Burke (J. Chem. Phys. 140, 18A533, 2014),
see also Perdew and Sun, arXiv:2206.09974.

The claim (site statement, closely paraphrased). For ρ ≥ 0 on ℝ³ let
D(ρ) = ½ ∬ ρ(x) ρ(y) / |x − y| dx dy, and let C₁ = sup D(ρ) / ∫ ρ^{4/3} over all ρ ≥ 0, ρ ≠ 0,
with ∫ ρ = 1 and ρ ∈ L^{4/3} (numerically C₁ ≈ 1.0918). Let φ₁, …, φ_N ∈ H¹(ℝ³; ℂ²) be
orthonormal in L², let γ(x,σ; y,τ) = Σᵢ φᵢ(x,σ) conj(φᵢ(y,τ)) and ρ(x) = Σ_σ γ(x,σ; x,σ).
Prove or disprove: for every N and every such family,
½ Σ_{σ,τ} ∬ |γ(x,σ; y,τ)|² / |x − y| dx dy ≤ C₁ ∫_{ℝ³} ρ^{4/3}.

In Li's notation the left side is −E_x[Φ] for the Slater determinant Φ of the spin-orbitals,
C₁ is the optimal one-electron constant of his eq. (10), and the conjecture is C* = C₁, where
C* is the best constant in E_x[Φ] ≥ −C* ∫ ρ^{4/3} over all determinants, all electron numbers
and all spin polarizations (C* ≥ C₁ follows from N = 1, where the left side is D(ρ)).
Known (per the site and Li 2026): the bound is proved for one- and two-electron systems, and for
all N it holds with 1.091840 in place of C₁, about 2.3e-5 above C₁. The question is open.

Direction. `main` asserts the conjectured answer yes: the inequality holds for every N and
every admissible family. A proof of the negation of `main` answers no.

Modelling choices.
* ℝ³ is `EuclideanSpace ℝ (Fin 3)` with its Lebesgue measure `volume`; |x − y| is the
  Euclidean distance, used through `edist`.
* Spin has two values, `Fin 2`. Orbital i is `φ i : Fin 2 → ℝ³ → ℂ`, a ℂ²-valued function
  written componentwise as φᵢ(x,σ) = `φ i σ x`. An orbital may mix the two spin components
  (general two-component spinors, as in the site statement); collinear spin-orbitals are
  the special case where one component vanishes. Restricted to collinear spin-orbitals, the
  statement is equivalent, via the spin-scaling relation of the exchange energy and the
  superadditivity of t ↦ t^{4/3}, to the spin-unpolarized form E_x ≥ −2^{−1/3} C₁ ∫ ρ^{4/3}
  in which Perdew and Sun state the conjecture.
* H¹(ℝ³; ℂ²) means each component `φ i σ` is in H¹(ℝ³; ℂ): it is square integrable and its
  L² class, viewed as a tempered distribution, lies in Mathlib's Sobolev space
  `TemperedDistribution.MemSobolev 1 2` (the Bessel potential space of order 1 and
  exponent 2, which is the usual H¹).
* Orthonormality in L²(ℝ³; ℂ²): Σ_σ ∫ conj(φᵢ(x,σ)) φⱼ(x,σ) dx = 1 if i = j and 0 otherwise.
  These are Bochner integrals of integrable functions, since all components are in L².
* γ and ρ are defined pointwise from the given functions; ρ is the real part of
  Σ_σ γ(x,σ; x,σ), which is real and equals Σᵢ Σ_σ |φᵢ(x,σ)|².
* Both sides of the inequality are values in [0, ∞] given by iterated lower Lebesgue integrals
  (`lintegral`), so no integrability side conditions are needed. On the diagonal x = y the
  integrand is a/0 = ∞ (or 0 when a = 0), which does not matter because a point is a null set
  for the inner integral. Changing an orbital on a null set changes neither side.
* C₁ is the supremum in [0, ∞] of D(ρ) / ∫ ρ^{4/3} over real functions ρ with ρ(x) ≥ 0 for
  all x, ρ integrable with ∫ ρ = 1, and ρ ∈ L^{4/3}; the condition ρ ≠ 0 follows from ∫ ρ = 1.
  For such ρ the denominator is positive and finite, so each ratio is the ordinary quotient.
  Mathematically the supremum is finite (Hardy–Littlewood–Sobolev) and is the number
  C₁ ≈ 1.091817 of the source.
* N ranges over all natural numbers; the case N = 0 (empty family, both sides 0) is included
  and trivial.
-/

namespace OMA.S_exchange_only_lieb_oxford_constant

open MeasureTheory
open scoped ENNReal

/-- Euclidean three-space ℝ³, with Lebesgue measure and the Euclidean distance. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A complex function on ℝ³ lies in H¹(ℝ³; ℂ): it is square integrable and the tempered
distribution of its L² class is in Mathlib's Sobolev space of order 1 and exponent 2. -/
def MemH1 (f : R3 → ℂ) : Prop :=
  ∃ hf : MemLp f 2, TemperedDistribution.MemSobolev 1 2
    (Lp.toTemperedDistribution (hf.toLp f))

/-- The one-body density matrix γ(x,σ; y,τ) = Σᵢ φᵢ(x,σ) conj(φᵢ(y,τ)) of the spin-orbitals
φᵢ(x,σ) = `φ i σ x`. -/
noncomputable def oneRDM {N : ℕ} (φ : Fin N → Fin 2 → R3 → ℂ)
    (x : R3) (σ : Fin 2) (y : R3) (τ : Fin 2) : ℂ :=
  ∑ i, φ i σ x * starRingEnd ℂ (φ i τ y)

/-- The density ρ(x) = Σ_σ γ(x,σ; x,σ), a real number (the real part of a real sum). -/
noncomputable def density {N : ℕ} (φ : Fin N → Fin 2 → R3 → ℂ) (x : R3) : ℝ :=
  (∑ σ, oneRDM φ x σ x σ).re

/-- The exchange term ½ Σ_{σ,τ} ∬ |γ(x,σ; y,τ)|² / |x − y| dx dy, as a value in [0, ∞]. -/
noncomputable def exchangeTerm {N : ℕ} (φ : Fin N → Fin 2 → R3 → ℂ) : ℝ≥0∞ :=
  2⁻¹ * ∑ σ, ∑ τ, ∫⁻ x, ∫⁻ y, ‖oneRDM φ x σ y τ‖ₑ ^ 2 / edist x y

/-- The Hartree energy D(ρ) = ½ ∬ ρ(x) ρ(y) / |x − y| dx dy of a nonnegative density,
as a value in [0, ∞]. -/
noncomputable def hartree (ρ : R3 → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x) * ENNReal.ofReal (ρ y) / edist x y

/-- The integral ∫ ρ^{4/3} of a nonnegative density, as a value in [0, ∞]. -/
noncomputable def lintegralPowFourThirds (ρ : R3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ x) ^ ((4 : ℝ) / 3)

/-- The admissible densities in the definition of C₁: ρ ≥ 0, ∫ ρ = 1 and ρ ∈ L^{4/3}. -/
def IsOneElectronDensity (ρ : R3 → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧ MemLp ρ (4 / 3)

/-- C₁ = sup D(ρ) / ∫ ρ^{4/3} over the admissible densities. -/
noncomputable def C₁ : ℝ≥0∞ :=
  ⨆ (ρ : R3 → ℝ) (_ : IsOneElectronDensity ρ), hartree ρ / lintegralPowFourThirds ρ

/-- Orthonormality in L²(ℝ³; ℂ²): Σ_σ ∫ conj(φᵢ(x,σ)) φⱼ(x,σ) dx = δᵢⱼ. -/
def IsOrthonormalFamily {N : ℕ} (φ : Fin N → Fin 2 → R3 → ℂ) : Prop :=
  ∀ i j, ∑ σ, ∫ x, starRingEnd ℂ (φ i σ x) * φ j σ x = if i = j then 1 else 0

/-- The conjectured exchange-only Lieb–Oxford inequality with the one-electron constant C₁:
for every N and every L²-orthonormal family of N spin-orbitals in H¹(ℝ³; ℂ²),
½ Σ_{σ,τ} ∬ |γ(x,σ; y,τ)|² / |x − y| ≤ C₁ ∫ ρ^{4/3}. -/
theorem main : ∀ (N : ℕ) (φ : Fin N → Fin 2 → R3 → ℂ),
    (∀ i σ, MemH1 (φ i σ)) → IsOrthonormalFamily φ →
    exchangeTerm φ ≤ C₁ * lintegralPowFourThirds (density φ) := by
  sorry

end OMA.S_exchange_only_lieb_oxford_constant

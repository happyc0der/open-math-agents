import Mathlib

/-!
# Some conjectures around magnetic modular forms (arXiv:2404.04085)

Correction: the earlier version stated only the Appendix B conjecture that the three candidates
C4, C6a and C6b for Γ₀(2) are magnetic, which the problem lists as background (new candidates are
presented), so it did not state the problem. The problem is the paper's general conjectures:
magnetic modular forms are closed under the SL(2, ℤ) action (Conjecture 3.1), Hecke operators
(Proposition 3.2, proved in the paper for depth d ≤ k - 1, kept with that bound) and Atkin–Lehner
involutions (Conjecture 3.3), and they are characterised by algebraic residues, nonzero only at
CM points (Conjecture 4.3), and vanishing period polynomials (Conjecture 5.1). The statement now
formalizes these with Definition 2.1 of magnetic depth, generalizing HasMagneticDepth from rational
q-series to forms with algebraic Fourier coefficients; the q-series definitions of the candidates
were removed.
-/

namespace OMA.S_arxiv_2404_04085

open Complex MvPolynomial

open scoped MatrixGroups

/-- The upper half-plane as a subset of `ℂ`. -/
def upper : Set ℂ := {z : ℂ | 0 < z.im}

/-- A matrix of `SL(2, ℤ)` viewed as a real matrix. -/
def toReal (γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ)

/-- The Möbius action `τ ↦ (aτ + b) / (cτ + d)` of a real matrix `(a b; c d)`. -/
noncomputable def mob (g : Matrix (Fin 2) (Fin 2) ℝ) (τ : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * τ + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * τ + (g 1 1 : ℂ))

/-- The weight `k` action (2.1) of the paper, `(f |_k g)(τ) = (cτ + d)^(-k) f(gτ)`,
with no determinant factor. -/
noncomputable def slash (k : ℤ) (g : Matrix (Fin 2) (Fin 2) ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun τ => ((g 1 0 : ℂ) * τ + (g 1 1 : ℂ)) ^ (-k) * f (mob g τ)

/-- `f(τ) = ∑_{n ∈ ℤ} a n q^(n/N)` with `q^(n/N) = exp(2πinτ/N)` for every `τ` of large enough
imaginary part. -/
def HasFourierExpansion (N : ℕ) (f : ℂ → ℂ) (a : ℤ → ℂ) : Prop :=
  ∃ Y : ℝ, ∀ τ : ℂ, Y < τ.im →
    HasSum (fun n : ℤ => a n * cexp (2 * Real.pi * I * n * τ / N)) (f τ)

/-- `f` is a meromorphic modular form of weight `k` for `Γ`, an element of the paper's space
`𝓜_k(Γ)`: meromorphic on the upper half-plane (in normal form, so removable singularities are
filled and the value at a pole is zero), invariant under the weight `k` action of `Γ`, and
meromorphic at every cusp: each `f |_k γ` with `γ ∈ SL(2, ℤ)` has a Laurent expansion in some
`q^(1/w)` with finitely many negative powers. -/
def IsMeromorphicModularForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℂ → ℂ) : Prop :=
  MeromorphicNFOn f upper ∧
    (∀ γ ∈ Γ, ∀ τ ∈ upper, slash k (toReal γ) f τ = f τ) ∧
    ∀ γ : SL(2, ℤ), ∃ w : ℕ, 0 < w ∧ ∃ a : ℤ → ℂ, (∃ n₀ : ℤ, ∀ n < n₀, a n = 0) ∧
      HasFourierExpansion w (slash k (toReal γ) f) a

/-- Definition 2.1: a form of level `N` is magnetic of depth `d` if its expansion
`∑_{n ≠ 0} a n q^(n/N)` at the cusp `∞` has no constant term and algebraic coefficients, and the
numbers `a n / n^d` have globally bounded denominators. -/
def HasMagneticDepth (N d : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ a : ℤ → ℂ, HasFourierExpansion N f a ∧ a 0 = 0 ∧ (∀ n, IsAlgebraic ℚ (a n)) ∧
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℤ, n ≠ 0 → IsIntegral ℤ ((D : ℂ) * a n / (n : ℂ) ^ d)

/-- Conjecture 3.1: for every `γ ∈ SL(2, ℤ)`, `f ↦ f |_k γ` maps magnetic forms of depth `d` in
`𝓜_k(Γ(N))` to magnetic forms of depth `d`. -/
def SL2Closure : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (k : ℤ) (d : ℕ), 0 < d → ∀ f : ℂ → ℂ,
    IsMeromorphicModularForm (CongruenceSubgroup.Gamma N) k f → HasMagneticDepth N d f →
      ∀ γ : SL(2, ℤ), HasMagneticDepth N d (slash k (toReal γ) f)

/-- The space `𝓜_k(Γ₀(N), χ)`: forms for `Γ₁(N)` with `f |_k γ = χ(a) f` for every
`γ = (a b; c d) ∈ Γ₀(N)` (the paper identifies `Γ₁(N)\Γ₀(N)` with `(ℤ/Nℤ)ˣ` by `γ ↦ a`). -/
def IsMeromorphicModularFormChar (N : ℕ) (χ : DirichletCharacter ℂ N) (k : ℤ)
    (f : ℂ → ℂ) : Prop :=
  IsMeromorphicModularForm (CongruenceSubgroup.Gamma1 N) k f ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ ∈ upper,
      slash k (toReal γ) f τ = χ ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N) * f τ

/-- The Hecke operator (3.2), `T_n f = n^(k-1) ∑_{ad = n, 0 ≤ b < d} χ(d) f |_k (a b; 0 d)`. -/
noncomputable def hecke (N : ℕ) (χ : DirichletCharacter ℂ N) (k : ℤ) (n : ℕ) (f : ℂ → ℂ) :
    ℂ → ℂ :=
  fun τ => (n : ℂ) ^ (k - 1) * ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
    χ ((n / a : ℕ) : ZMod N) * slash k !![(a : ℝ), (b : ℝ); 0, ((n / a : ℕ) : ℝ)] f τ

/-- Proposition 3.2 (proved in the paper): for `n` coprime to `N`, `T_n` maps magnetic forms of
depth `d ≤ k - 1` in `𝓜_k(Γ₀(N), χ)` to magnetic forms of depth `d`. -/
def HeckeClosure : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N) (k : ℤ) (d : ℕ), 0 < d → (d : ℤ) ≤ k - 1 →
    ∀ f : ℂ → ℂ, IsMeromorphicModularFormChar N χ k f → HasMagneticDepth N d f →
      ∀ n : ℕ, 0 < n → Nat.Coprime n N → HasMagneticDepth N d (hecke N χ k n f)

/-- The matrix `(1/√Q) (Qx y; Nz Qw)` of the Atkin–Lehner involution `W_Q`. -/
noncomputable def atkinLehner (N Q : ℕ) (x y z w : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt Q)⁻¹ • !![(Q : ℝ) * x, (y : ℝ); (N : ℝ) * z, (Q : ℝ) * w]

/-- Conjecture 3.3: for an exact divisor `Q` of `N` and integers `x y z w` with
`det (Qx y; Nz Qw) = Q`, `y ≡ 1 mod Q` and `x ≡ 1 mod N/Q`, the Atkin–Lehner involution
`W_Q f = f |_k (1/√Q) (Qx y; Nz Qw)` maps magnetic forms of depth `d` in `𝓜_k(Γ₁(N))` to
magnetic forms of depth `d`. -/
def AtkinLehnerClosure : Prop :=
  ∀ (N Q : ℕ), 0 < N → Q ∣ N → Nat.Coprime Q (N / Q) →
    ∀ x y z w : ℤ, (Q : ℤ) * x * ((Q : ℤ) * w) - y * ((N : ℤ) * z) = Q →
      y ≡ 1 [ZMOD Q] → x ≡ 1 [ZMOD (N / Q : ℕ)] →
      ∀ (k : ℤ) (d : ℕ), 0 < d → ∀ f : ℂ → ℂ,
        IsMeromorphicModularForm (CongruenceSubgroup.Gamma1 N) k f → HasMagneticDepth N d f →
          HasMagneticDepth N d (slash k (atkinLehner N Q x y z w) f)

/-- `ρ` is the residue of `g` at `τ₀`: the integral of `g` over every small enough circle around
`τ₀` is `2πiρ`. -/
def HasResidueAt (g : ℂ → ℂ) (τ₀ ρ : ℂ) : Prop :=
  ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), circleIntegral g τ₀ r = 2 * Real.pi * I * ρ

/-- A complex multiplication point: a root of an integer quadratic polynomial with nonzero
leading coefficient (for a point of the upper half-plane, an imaginary quadratic number). -/
def IsCMPoint (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

/-- Conjecture 4.3: if `f` is magnetic of weight `k`, then for `0 ≤ m ≤ k - 2` the residues of
`τ^m f(τ)` lie in `(2πi)^(-k/2) ℚ̄` and vanish away from CM points. -/
def ResidueConjecture : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ Γ : Subgroup SL(2, ℤ), CongruenceSubgroup.Gamma N ≤ Γ →
    ∀ (k : ℤ) (d : ℕ), 0 < d → ∀ f : ℂ → ℂ,
      IsMeromorphicModularForm Γ k f → HasMagneticDepth N d f →
        ∀ τ₀ ∈ upper, ∀ m : ℕ, (m : ℤ) ≤ k - 2 → ∀ ρ : ℂ,
          HasResidueAt (fun τ => τ ^ m * f τ) τ₀ ρ →
            (∃ α : ℂ, IsAlgebraic ℚ α ∧ ρ = α / (2 * Real.pi * I) ^ ((k : ℂ) / 2)) ∧
              (ρ ≠ 0 → IsCMPoint τ₀)

/-- `Λ_f`: the `ℚ`-span of the numbers `(2πi)^k Res_{τ₁} τ^m f(τ)` with `0 ≤ m ≤ k - 2` and `τ₁`
in the upper half-plane. -/
noncomputable def residueSpan (k : ℕ) (f : ℂ → ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {z : ℂ | ∃ τ₁ ∈ upper, ∃ m : ℕ, m + 2 ≤ k ∧ ∃ ρ : ℂ,
    HasResidueAt (fun τ => τ ^ m * f τ) τ₁ ρ ∧ z = (2 * Real.pi * I) ^ k * ρ}

/-- The action (5.1) on polynomials in `X = X 0` and `Y = X 1`: `P |γ = P(aX + bY, cX + dY)`. -/
noncomputable def polyAct (γ : SL(2, ℤ)) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  bind₁ (fun i : Fin 2 => C ((γ : Matrix (Fin 2) (Fin 2) ℤ) i 0 : ℂ) * X 0 +
    C ((γ : Matrix (Fin 2) (Fin 2) ℤ) i 1 : ℂ) * X 1) P

/-- Coefficient `e` of `(2πi)^(k-1)/(k-2)! ∫_p (X - τY)^(k-2) f(τ) dτ` for the weight `k = j + 2`,
along a path `p` parametrized by `[0, 1]`. -/
noncomputable def periodCoeff (j : ℕ) (f : ℂ → ℂ) (p : ℝ → ℂ) (e : Fin 2 →₀ ℕ) : ℂ :=
  (2 * Real.pi * I) ^ (j + 1) / (j.factorial : ℂ) *
    ∫ t in (0 : ℝ)..1, coeff e ((X 0 - C (p t) * X 1) ^ j) * f (p t) * deriv p t

/-- The class `C_f` vanishes in `H¹(Γ, V_{k-2}(ℂ/Λ_f))`, `k = j + 2`: for every base point `τ₀`
where `f` is holomorphic there is `P ∈ V_{k-2}(ℂ)` such that, for every `γ ∈ Γ` and every `C¹`
path from `γ⁻¹τ₀` to `τ₀` in the upper half-plane avoiding the poles of `f`, the period polynomial
`C_{f,τ₀}(γ)` equals `P |γ - P` modulo `Λ_f`, coefficient by coefficient. -/
def PeriodsVanish (Γ : Subgroup SL(2, ℤ)) (j : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ τ₀ ∈ upper, AnalyticAt ℂ f τ₀ →
    ∃ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous j ∧
      ∀ γ ∈ Γ, ∀ p : ℝ → ℂ, ContDiff ℝ 1 p → p 0 = mob (toReal γ⁻¹) τ₀ → p 1 = τ₀ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ upper ∧ AnalyticAt ℂ f (p t)) →
          ∀ e : Fin 2 →₀ ℕ,
            periodCoeff j f p e - coeff e (polyAct γ P - P) ∈ residueSpan (j + 2) f

/-- Conjecture 5.1: let `f ∈ 𝓜_k(Γ)` with `k > 2` (here `k = j + 2`) have algebraic Fourier
coefficients and algebraic residues, `Λ_f ⊆ (2πi)^(k/2) ℚ̄`. Then `f` is magnetic if and only if
`C_f = 0`. -/
def PeriodConjecture : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ Γ : Subgroup SL(2, ℤ), CongruenceSubgroup.Gamma N ≤ Γ →
    ∀ (j : ℕ), 0 < j → ∀ f : ℂ → ℂ, IsMeromorphicModularForm Γ ((j : ℤ) + 2) f →
      (∃ a : ℤ → ℂ, HasFourierExpansion N f a ∧ ∀ n, IsAlgebraic ℚ (a n)) →
      (∀ z ∈ residueSpan (j + 2) f,
        ∃ α : ℂ, IsAlgebraic ℚ α ∧ z = (2 * Real.pi * I) ^ (((j : ℂ) + 2) / 2) * α) →
      ((∃ d : ℕ, 0 < d ∧ HasMagneticDepth N d f) ↔ PeriodsVanish Γ j f)

/-- Conjectures 3.1, 3.3, 4.3 and 5.1 and Proposition 3.2 of arXiv:2404.04085. -/
theorem main :
    SL2Closure ∧ HeckeClosure ∧ AtkinLehnerClosure ∧ ResidueConjecture ∧ PeriodConjecture := by
  sorry

end OMA.S_arxiv_2404_04085

import Mathlib

/-!
# Is the set of masses with a TFDW atomic minimizer an interval?

Source: the Left to Solve problem tfdw-atom-existence-masses-interval, built on
L. Aguirre Salazar, S. Alama and L. Bronsard, Mass splitting in the Thomas–Fermi–Dirac–von
Weizsäcker model with background potential, arXiv:1910.02104, which states it as an open
question whether the set M_V of masses for which the minimum is attained is an interval, for
any choice of the potential V. The site asks it for the atomic potential V(x) = Z/|x| (one
nucleus of charge Z at the origin). See also R. L. Frank, P. T. Nam and H. Van Den Bosch,
The ionization conjecture in Thomas–Fermi–Dirac–von Weizsäcker theory, arXiv:1606.07355
(Comm. Pure Appl. Math. 2018).

The claim (site statement, closely paraphrased). Fix a nuclear charge Z > 0 and constants
c_TF, c_D > 0. For u ∈ H¹(ℝ³), u ≥ 0, let ρ = u² and
  E(u) = ∫ (|∇u|² + c_TF ρ^{5/3} − c_D ρ^{4/3} − Z ρ/|x|) dx + ½ ∬ ρ(x) ρ(y)/|x − y| dx dy,
and for m > 0 let I(m) = inf {E(u) : ∫ u² = m}. Let M be the set of m > 0 for which I(m) is
attained. Question: is M an interval for all Z, c_TF, c_D > 0? The site asks to settle it by a
proof, or by parameters and 0 < m₁ < m₂ with m₂ ∈ M and m₁ ∉ M.

Known (per the site and the sources): (0, Z] ⊆ M (Lions 1987); (Z, Z + ε) ⊆ M for some ε > 0
(Le Bris 1993); M is bounded, since there is no minimizer for m > Z + C with a universal C
(Frank, Nam and Van Den Bosch 2018). Whether M is an interval is open.

Direction. `main` asserts the answer yes, in the form of the site's criterion: for all
Z, c_TF, c_D > 0, if 0 < m₁ < m₂ and m₂ ∈ M then m₁ ∈ M. The negation of `main` is exactly the
site's negative answer (parameters and 0 < m₁ < m₂ with m₂ ∈ M and m₁ ∉ M), so a disproof of
`main` answers no. `main` implies that every M is an interval (order-connected); conversely,
since (0, Z] ⊆ M by Lions' theorem, M being an interval implies `main`. The sources pose the
question without conjecturing an answer; `main` takes the yes direction, which the site
describes as monotone ionisation: an atom that can hold a given electronic charge can also
hold any smaller one.

Modelling choices.
* ℝ³ is `EuclideanSpace ℝ (Fin 3)` with its Lebesgue measure `volume` and the Euclidean norm,
  so |x| is ‖x‖ and |x − y| is ‖x − y‖.
* H¹(ℝ³) through weak gradients: a pair (u, g) with u : ℝ³ → ℝ in L², g : ℝ³ → ℝ³ in L², and
  ∫ u ∂ᵢφ = −∫ gᵢ φ for every smooth compactly supported test function φ : ℝ³ → ℝ and every
  coordinate i, where ∂ᵢφ(x) is the Fréchet derivative of φ at x applied to the i-th unit
  vector. Then g is the weak gradient ∇u, unique up to a null set, and |∇u|² is ‖g‖².
* The admissible pairs of mass m are those (u, g) with u(x) ≥ 0 for every x and ∫ u² = m.
  Asking u ≥ 0 everywhere rather than almost everywhere changes nothing, as every quantity
  involved is unchanged when u is changed on a null set. The source paper minimizes over all
  real u ∈ H¹ without a sign condition; this gives the same set M, because E(|u|) = E(u) for
  real u ∈ H¹ (|∇|u|| = |∇u| almost everywhere), as the source paper notes.
* The energy uses Bochner integrals: the one-body terms in one integral, and the Coulomb term
  as the iterated integral over x of the integral over y of u(x)² u(y)² / ‖x − y‖. For
  u ∈ H¹(ℝ³) every integrand is integrable: ‖g‖² because g ∈ L²; |u|^{10/3} and |u|^{8/3} by
  the Sobolev embedding of H¹(ℝ³) into L^p for 2 ≤ p ≤ 6; u²/|x| by Hardy's inequality and
  Cauchy–Schwarz; and u(x)² u(y)²/|x − y| on ℝ³ × ℝ³ by the Hardy–Littlewood–Sobolev
  inequality, as u² ∈ L^{6/5}. Hence these Bochner integrals are the true values, and by
  Fubini the iterated integral is the double integral. Lean's convention a/0 = 0 at x = 0 and
  on the diagonal x = y only affects null sets. ρ^{5/3} and ρ^{4/3} are real powers of the
  nonnegative number u(x)².
* I(m) is attained means: some admissible pair of mass m has energy at most the energy of
  every admissible pair of mass m. This is the usual meaning of an attained infimum and avoids
  the junk value of `sInf` on sets that are not bounded below. The energy of a pair does not
  depend on the choice of g, which u determines up to a null set.
* M is `massSet Z cTF cD`, the set of m with 0 < m for which I(m) is attained. Z, c_TF, c_D and
  the masses m are real numbers (masses need not be integers). The coefficient of |∇u|² is 1,
  as in the site statement and in the source paper.
-/

namespace OMA.S_tfdw_atom_existence_masses_interval

open MeasureTheory
open scoped ContDiff

/-- Euclidean three-space ℝ³, with Lebesgue measure `volume` and the Euclidean norm. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Test functions: smooth (C^∞) compactly supported real functions on ℝ³. -/
def IsTest (φ : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `g` is a weak gradient of `u`: ∫ u ∂ᵢφ = −∫ gᵢ φ for every test function φ and every
coordinate i, with ∂ᵢφ(x) the derivative of φ at x in the direction of the i-th unit vector. -/
def IsWeakGradient (u : E3 → ℝ) (g : E3 → E3) : Prop :=
  ∀ φ : E3 → ℝ, IsTest φ → ∀ i : Fin 3,
    ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x

/-- `u ∈ H¹(ℝ³)` with weak gradient `g`: u ∈ L²(ℝ³), g ∈ L²(ℝ³; ℝ³) and g is a weak gradient
of u. -/
def IsH1 (u : E3 → ℝ) (g : E3 → E3) : Prop :=
  MemLp u 2 ∧ MemLp g 2 ∧ IsWeakGradient u g

/-- The TFDW energy of u with gradient g (ρ = u²):
∫ (|∇u|² + c_TF ρ^{5/3} − c_D ρ^{4/3} − Z ρ/|x|) dx + ½ ∫∫ ρ(x) ρ(y)/|x − y| dy dx. -/
noncomputable def energy (Z cTF cD : ℝ) (u : E3 → ℝ) (g : E3 → E3) : ℝ :=
  (∫ x, (‖g x‖ ^ 2 + cTF * (u x ^ 2) ^ ((5 : ℝ) / 3) - cD * (u x ^ 2) ^ ((4 : ℝ) / 3)
      - Z / ‖x‖ * u x ^ 2)) +
    1 / 2 * ∫ x, ∫ y, u x ^ 2 * u y ^ 2 / ‖x - y‖

/-- The admissible pairs of mass m: u ∈ H¹(ℝ³) with weak gradient g, u ≥ 0 and ∫ u² = m. -/
def Admissible (m : ℝ) (u : E3 → ℝ) (g : E3 → E3) : Prop :=
  IsH1 u g ∧ (∀ x, 0 ≤ u x) ∧ ∫ x, u x ^ 2 = m

/-- I(m) is attained: some admissible pair of mass m minimizes the energy among all admissible
pairs of mass m. -/
def IsAttained (Z cTF cD m : ℝ) : Prop :=
  ∃ (u : E3 → ℝ) (g : E3 → E3), Admissible m u g ∧
    ∀ (v : E3 → ℝ) (h : E3 → E3), Admissible m v h → energy Z cTF cD u g ≤ energy Z cTF cD v h

/-- The set M of masses m > 0 for which I(m) is attained. -/
def massSet (Z cTF cD : ℝ) : Set ℝ :=
  {m | 0 < m ∧ IsAttained Z cTF cD m}

/-- The answer yes: for all Z, c_TF, c_D > 0, if 0 < m₁ < m₂ and m₂ ∈ M then m₁ ∈ M; so M is an
interval (and, given (0, Z] ⊆ M, this is equivalent to M being an interval). Its negation is
the site's negative answer: parameters and 0 < m₁ < m₂ with m₂ ∈ M and m₁ ∉ M. -/
theorem main : ∀ Z cTF cD : ℝ, 0 < Z → 0 < cTF → 0 < cD →
    ∀ m₁ m₂ : ℝ, 0 < m₁ → m₁ < m₂ → m₂ ∈ massSet Z cTF cD → m₁ ∈ massSet Z cTF cD := by
  sorry

end OMA.S_tfdw_atom_existence_masses_interval

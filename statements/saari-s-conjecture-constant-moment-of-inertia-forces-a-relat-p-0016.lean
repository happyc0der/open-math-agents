import Mathlib

/-!
# Saari's conjecture: constant moment of inertia forces a relative equilibrium ($n\ge 4$ bodies)

Source: https://www.ams.org/journals/tran/2005-357-08/S0002-9947-04-03527-5/
Credit: @happyc0der

The claim (problem page, Left to Solve problem
saari-s-conjecture-constant-moment-of-inertia-forces-a-relat-p-0016, a community proposal). Fix
n ≥ 2, a dimension d ∈ {2, 3} and masses m_1, ..., m_n > 0. A solution of the Newtonian n-body
problem is a twice differentiable map q = (q_1, ..., q_n) : J → (ℝ^d)^n on an open interval
J ⊆ ℝ with q_i(t) ≠ q_j(t) for all t ∈ J and all i ≠ j, such that for every i

  m_i q_i'' = ∑_{j ≠ i} m_i m_j (q_j - q_i) / |q_j - q_i|^3

(gravitational constant 1). With M = ∑_i m_i and the centre of mass c = (1/M) ∑_i m_i q_i, the
moment of inertia about the centre of mass is
I(t) = ∑_i m_i |q_i(t) - c(t)|^2 = (1/M) ∑_{i<j} m_i m_j |q_i(t) - q_j(t)|^2.
The solution is a relative equilibrium if every mutual distance |q_i(t) - q_j(t)| is constant on J,
i.e. the bodies move as a rigid body. Conjecture (Saari, 1970): for every n ≥ 2, every d ∈ {2, 3}
and all positive masses, if I is constant on J, then the solution is a relative equilibrium.
What is asked: prove or refute the conjecture. A refutation is one solution, for some n ≥ 4, with
constant I and at least one non-constant mutual distance. A proof must cover every n ≥ 4,
d ∈ {2, 3} and all positive masses.

Status (problem page): open for n ≥ 4. The case n = 3 is proved (McCord 2004 for three equal
masses; Moeckel, Trans. Amer. Math. Soc. 357 (2005), computer-assisted, for the planar problem with
arbitrary positive masses; Moeckel 2008 for three bodies in ℝ^d), and so is the collinear case for
every n (Diacu, Pérez-Chavela and Santoprete 2005). The preprint claiming the general case
(Tibboel, arXiv:2212.09718, December 2022) is withdrawn, with the comment (14 October 2026) that
the proof is incomplete. For four equal masses in the plane, a preprint of 1 December 2026 (Mitra
and Cao, arXiv:2612.01111, not refereed) announces a proof. The analogue for the inverse-square
potential is false (Roberts 2006), so a proof must use the Newtonian exponent.

Direction. `main` asserts the conjecture for n ≥ 4: every collision-free, twice differentiable
solution of the Newtonian n-body equations with n ≥ 4 bodies in dimension d ∈ {2, 3} and positive
masses, whose moment of inertia about the centre of mass is constant on an open interval J, has
every mutual distance constant on J. A Lean disproof of `main` is exactly a refutation as the page
asks for one: a single such solution, for some n ≥ 4, with constant moment of inertia and some
non-constant mutual distance.

Modelling choices.
* Bodies live in `EuclideanSpace ℝ (Fin d)`, so |x| is the Euclidean norm (not the sup norm of
  `Fin d → ℝ`); the dimension ranges over d ∈ {2, 3} exactly (`d = 2 ∨ d = 3`). Collinear and
  planar motions in dimension 3 are included, as on the page.
* n ≥ 4, as asked under What is asked. The cases n = 2 (trivial: I = (m_1 m_2 / M) |q_1 - q_2|^2)
  and n = 3 (Moeckel's theorems) are known, so the conjecture for all n ≥ 2 has the same truth value
  as `main`; `main` does not ask for a new proof of them.
* A configuration is `x : Fin n → EuclideanSpace ℝ (Fin d)` and a motion is
  `q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)`, with `q t i` the position of body i at time t. The
  values of q outside J play no role: J is open, so the derivatives at points of J, the equations,
  the moment of inertia on J and the distances on J only depend on q restricted to J (a map
  J → (ℝ^d)^n can be extended to ℝ arbitrarily, for instance by zero).
* Twice differentiable on J: q is differentiable at every t ∈ J and its derivative `deriv q` is
  differentiable at every t ∈ J. The acceleration of body i at time t is `deriv (deriv q) t i`
  (the derivative of a map into the finite product `Fin n → E` is taken componentwise). Since J is
  open, `deriv q` agrees near each point of J with the true derivative of q on J. The equations
  force the acceleration to be continuous, so asking for C^2 instead gives the same solutions.
* Newton's equations are written exactly as on the page, with the factor m_i on both sides and
  gravitational constant 1:
  m_i • q_i''(t) = ∑_{j ≠ i} (m_i m_j / ‖q_j(t) - q_i(t)‖^3) • (q_j(t) - q_i(t)).
* No collisions: q_i(t) ≠ q_j(t) for every t ∈ J and all i ≠ j.
* An open interval is a nonempty, open, order-connected subset of ℝ (`IsOpen J`,
  `J.OrdConnected`, `J.Nonempty`); unbounded intervals and ℝ itself are included. Nonemptiness
  changes nothing: on the empty set the conclusion holds trivially.
* The centre of mass and the moment of inertia are the page's first formulas:
  c = M⁻¹ ∑_i m_i x_i and I = ∑_i m_i ‖x_i - c‖^2. The centre of mass is not normalised to the
  origin. For M ≠ 0 the page's second formula (1/M) ∑_{i<j} m_i m_j ‖x_i - x_j‖^2 gives the same
  number (proved in Lean in a scratch file).
* I constant on J: there is a C with I(q(t)) = C for all t ∈ J. Relative equilibrium, as the page
  defines it: for all i and j there is a c with ‖q_i(t) - q_j(t)‖ = c for all t ∈ J.
-/

namespace OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016

open Finset

/-- The centre of mass `c = M⁻¹ ∑ᵢ mᵢ xᵢ` of the configuration `x`, where `M = ∑ᵢ mᵢ`. -/
noncomputable def centreOfMass {n d : ℕ} (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

/-- The moment of inertia of the configuration `x` about its centre of mass,
`I = ∑ᵢ mᵢ ‖xᵢ - c‖²`. -/
noncomputable def inertia {n d : ℕ} (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, m i * ‖x i - centreOfMass m x‖ ^ 2

/-- `q` is a solution on `J` of the Newtonian `n`-body problem with masses `m` (gravitational
constant `1`): no two bodies collide at any time of `J`, `q` is twice differentiable at every
point of `J`, and for every body `i` and every `t ∈ J`,
`mᵢ qᵢ''(t) = ∑_{j ≠ i} mᵢ mⱼ (qⱼ(t) - qᵢ(t)) / ‖qⱼ(t) - qᵢ(t)‖³`. -/
def IsNewtonSolution {n d : ℕ} (m : Fin n → ℝ) (J : Set ℝ)
    (q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ∈ J, ∀ i j, i ≠ j → q t i ≠ q t j) ∧
  (∀ t ∈ J, DifferentiableAt ℝ q t) ∧
  (∀ t ∈ J, DifferentiableAt ℝ (deriv q) t) ∧
  (∀ t ∈ J, ∀ i, m i • deriv (deriv q) t i =
      ∑ j ∈ univ.erase i, (m i * m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i))

/-- **Saari's conjecture for n ≥ 4 bodies.** For n ≥ 4 bodies in dimension 2 or 3 with positive
masses, every solution of the Newtonian n-body problem on an open interval `J` whose moment of
inertia about the centre of mass is constant on `J` is a relative equilibrium: every mutual
distance `‖q t i - q t j‖` is constant on `J`. -/
theorem main : ∀ (n : ℕ), 4 ≤ n → ∀ (d : ℕ), (d = 2 ∨ d = 3) →
    ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ (J : Set ℝ), IsOpen J → J.OrdConnected → J.Nonempty →
    ∀ (q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)), IsNewtonSolution m J q →
    (∃ C : ℝ, ∀ t ∈ J, inertia m (q t) = C) →
    ∀ i j : Fin n, ∃ c : ℝ, ∀ t ∈ J, ‖q t i - q t j‖ = c := by
  sorry

end OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016

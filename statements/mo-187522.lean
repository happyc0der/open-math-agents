import Mathlib

/-!
# Gromov width of cotangent disk bundle

Source: https://mathoverflow.net/questions/187522
Asked by Xiaoyang Chen (MathOverflow, 2014-11-19; CC BY-SA). Credit: @happyc0der

## The question

Given a symplectic manifold (M^{2n}, ω), the Gromov width of M is defined to be
w(M) = sup{πr² | B^{2n}(r) → M}. The asker wants the explicit value of w(D*Sⁿ), where D*Sⁿ is
the unit disk bundle in T*Sⁿ. The question has no answers. Its one comment (alvarezpaiva,
2014-11-25) suggests looking at balls that miss a whole fiber, say over the north pole, where
stereographic projection opens the sphere up into an unbounded domain of ℝ^{2n}. As in the
site brief, D*Sⁿ is the set of covectors of norm ≤ 1 for the round metric of the unit sphere,
with the canonical symplectic form of T*Sⁿ, and B^{2n}(r) ⊂ (ℝ^{2n}, ω_std) is the ball of
radius r.

## What `main` states

The values known in the literature: w(D*S¹) = 4π, and w(D*Sⁿ) = 2π for every n ≥ 2.
A disproof of `main` would show that one of these values is wrong.

* n = 1: D*S¹ is the annulus S¹ × [-1, 1] of area 4π, and the Gromov width of a connected
  surface is its area.
* n = 2: B. Ferreira and V. G. B. Ramos, Symplectic embeddings into disk cotangent bundles,
  J. Fixed Point Theory Appl. 24 (2022), arXiv 2110.02312, Theorem 1.1: the Gromov width of
  (D*S², ω_can) is 2π, for the round metric of the unit sphere and ‖p‖ ≤ 1; the open ball of
  capacity 2π embeds (Theorem 1.1 (i)) and ECH capacities give the upper bound.
* every n ≥ 2: F. Broćić and D. Cant, Parametric Gromov width of Liouville domains, arXiv
  2504.15207, Theorem 2 with a = 1: Gr([pt], Ω₁) = 2π for the unit codisk bundle Ω₁ of the
  round unit sphere, n ≥ 2 (Gr([pt], -) is the classical Gromov width). They call this fact
  known and refer to A. Kislev and E. Shelukhin, Bounds on spectral norms and barcodes,
  Geom. Topol. 25 (2021), 3257-3350, section 6.3, where, for n ≥ 3, balls of capacity A - ε
  (A the area of a line) are built in the quadric Qⁿ by lifting a ball of CPⁿ minus Qⁿ⁻¹
  through the double cover Qⁿ → CPⁿ branched along Qⁿ⁻¹ (in Qⁿ a hyperplane section) and
  applying Moser's method. The lower bound 2π also follows directly: CPⁿ minus the quadric
  Qⁿ⁻¹, with lines of area 2π, is the open unit codisk bundle of RPⁿ (with the metric of the
  unit sphere) and contains balls of every capacity below 2π (their section 6.3.2), and such
  a ball lifts through the double cover D*Sⁿ → D*RPⁿ. Qⁿ minus a hyperplane section, with
  lines of area 2π, is the open unit codisk bundle of the round unit sphere; the matching
  upper bound comes from this compactification and Gromov's argument with J-holomorphic lines
  through every point of Qⁿ. For n ≥ 3 it is also the upper bound in Theorem 3 of Broćić and
  Cant at a = 1, where their metric is the round one.

## Modelling choices

* ℝ^{2n} is `EuclideanSpace ℝ (Fin n ⊕ Fin n)` with coordinates x_i = u (inl i) and
  y_i = u (inr i). Its norm is Euclidean, so `Metric.ball 0 r` is the round open ball
  B^{2n}(r), and `ω₀` is the standard form Σ dx_i ∧ dy_i. Open or closed balls give the same
  supremum.
* T*Sⁿ is modelled inside T*ℝ^{n+1} = ℝ^{n+1} × ℝ^{n+1} (q = inl, p = inr) as the set of
  (q, p) with |q| = 1 and q · p = 0: through the round metric, a covector at q is represented
  by the unique p orthogonal to q that induces it, and its norm is |p|. The tautological form
  p · dq of T*ℝ^{n+1} pulls back to the tautological form of T*Sⁿ, so Σ dq_i ∧ dp_i restricts
  to the canonical symplectic form. Broćić and Cant use the same model of the codisk bundle,
  {q + ip ∈ ℂ^{n+1} : ‖q‖ = 1, ⟨q, p⟩ = 0, ‖p‖ ≤ a}. The sign convention for ω_can does not
  matter: the reflection (x, y) ↦ (x, -y) preserves the ball and reverses ω_std.
* A symplectic embedding of B^{2n}(r) is a map f that is C^∞ on the ball, restricts to a
  topological embedding of the ball, maps the ball into D*Sⁿ, and whose derivative pulls `ω₀`
  back to `ω₀` at every point of the ball. As the image lies in the submanifold T*Sⁿ, this is
  the usual notion (the pullback condition makes f an immersion). Asking only for injective
  immersions gives the same supremum (restrict to smaller balls).
* Covectors of norm ≤ 1 (the brief) or < 1 give the same width: an open 2n-ball embedded in
  D*Sⁿ never meets the boundary |p| = 1, by invariance of domain.
* The width is the supremum of πr² over the radii r > 0 that admit such an embedding, taken in
  `ENNReal`, so that an unbounded set would give ⊤ rather than a junk real value.
* n = 0 is excluded as degenerate: D*S⁰ is two points and every ball B⁰(r) is a point, so the
  width is ⊤.
* Non-vacuity: for n = 1 the chart (θ, t) ↦ ((cos θ, sin θ), t (-sin θ, cos θ)) satisfies
  `IsSymplecticBallEmbedding 1 1`; for every n ≥ 1 the cotangent lift of the inverse
  stereographic projection, (x, ξ) ↦ (((1 - |x|²), 2x) / (1 + |x|²),
  (-x · ξ, (1 + |x|²) ξ / 2 - (x · ξ) x)), is a symplectic embedding of B^{2n}(1). Its image
  misses the fiber over (-1, 0, ..., 0), and its inverse is the opening-up map of the comment.
-/

namespace OMA.S_mo_187522

open scoped ContDiff

/-- ℝ^{2n}, with coordinates x_i = u (Sum.inl i) and y_i = u (Sum.inr i) and the Euclidean
norm. -/
abbrev BallModel (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The standard symplectic form ω₀ = Σ dx_i ∧ dy_i on ℝ^{2n}. -/
noncomputable def ω₀ {n : ℕ} (u v : BallModel n) : ℝ :=
  ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

/-- The unit codisk bundle D*Sⁿ of the round unit sphere: the points (q, p) of
T*ℝ^{n+1} = ℝ^{n+1} × ℝ^{n+1} (q = Sum.inl, p = Sum.inr) with |q| = 1, q · p = 0 and
|p| ≤ 1. -/
def unitCodiskBundle (n : ℕ) : Set (BallModel (n + 1)) :=
  {z | ∑ i, z (Sum.inl i) ^ 2 = 1 ∧ ∑ i, z (Sum.inl i) * z (Sum.inr i) = 0 ∧
    ∑ i, z (Sum.inr i) ^ 2 ≤ 1}

/-- f is a symplectic embedding of the open ball B^{2n}(r) into D*Sⁿ: smooth on the ball,
a topological embedding of the ball, with image in D*Sⁿ, and pulling the ambient form
Σ dq_i ∧ dp_i back to the standard form. -/
def IsSymplecticBallEmbedding (n : ℕ) (r : ℝ) (f : BallModel n → BallModel (n + 1)) : Prop :=
  ContDiffOn ℝ ∞ f (Metric.ball 0 r) ∧
  Topology.IsEmbedding (fun z : Metric.ball (0 : BallModel n) r ↦ f z) ∧
  Set.MapsTo f (Metric.ball 0 r) (unitCodiskBundle n) ∧
  ∀ z ∈ Metric.ball (0 : BallModel n) r, ∀ u v : BallModel n,
    ω₀ (fderiv ℝ f z u) (fderiv ℝ f z v) = ω₀ u v

/-- The Gromov width w(D*Sⁿ) = sup {πr² : B^{2n}(r) embeds symplectically into D*Sⁿ}. -/
noncomputable def gromovWidth (n : ℕ) : ENNReal :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : ∃ f, IsSymplecticBallEmbedding n r f),
    ENNReal.ofReal (Real.pi * r ^ 2)

/-- The Gromov width of the unit codisk bundle of the round unit sphere: 4π for S¹, and 2π for
Sⁿ with n ≥ 2. -/
theorem main : gromovWidth 1 = ENNReal.ofReal (4 * Real.pi) ∧
    ∀ n : ℕ, 2 ≤ n → gromovWidth n = ENNReal.ofReal (2 * Real.pi) := by
  sorry

end OMA.S_mo_187522

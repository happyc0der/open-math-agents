import Mathlib

/-!
# Power-law asymptotics for optimal analytic continuation

Source: https://arxiv.org/html/1812.05715
Credit: @romechenko

This is the power-law principle in (2.7), the interior-curve conjecture
stated in the abstract. We use the actual supremum of the evaluation
error. Theorem 2.1 and its admissible maximizer bound this supremum
between the paper's M and 3M/2, which have the same logarithmic rate.
The curve is represented by a regular C¹ parametrization on a compact
interval. The squared Hardy norm is the supremum of the squared norms
on horizontal lines, and the curve norm uses arclength.

Correction: the merged version also admitted closed curves (γ 0 = γ 1,
injective on [0, 1)). For a circle around z the mean value property bounds
|f(z)| by a constant times the L² norm on the curve, so the supremum is
O(ε), the log ratio cannot tend to a number below 1, and main was disproved
this way. The paper's curves are simple arcs: Theorem 2.1 takes a simple
curve, Lemma 4.2 (the range of K is dense) uses that the plane minus the
reflected curve is connected, which fails for a closed curve, and the claim
that p_z is not in the range of K fails for a closed curve around z. So
IsInteriorCurve now asks for injectivity on all of [0, 1]; nothing else
changed.
-/

namespace OMA.S_arxiv_1812_05715

open Filter MeasureTheory Set
open scoped Topology

/-- The open upper half-plane. -/
def upperHalfPlane : Set ℂ := {z | 0 < z.im}

/-- A regular simple arc in the interior of the upper half-plane. -/
def IsInteriorCurve (γ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 1 γ (Icc 0 1) ∧
    InjOn γ (Icc 0 1) ∧
    MapsTo γ (Icc 0 1) upperHalfPlane ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ≠ 0

/-- The Hardy unit ball, described by the integrals on horizontal lines. -/
def InHardyUnitBall (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f upperHalfPlane ∧
    ∀ y : ℝ, 0 < y →
      (∫⁻ x : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) ≤ 1

/-- The square of the L² norm of a function on the curve. -/
noncomputable def curveNormSq (γ : ℝ → ℂ) (f : ℂ → ℂ) : ENNReal :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖f (γ t)‖ ^ 2 * ‖deriv γ t‖)

/-- The largest possible magnitude of the continuation at z. -/
noncomputable def optimalValue (γ : ℝ → ℂ) (z : ℂ) (ε : ℝ) : ℝ :=
  sSup {r | ∃ f : ℂ → ℂ,
    InHardyUnitBall f ∧ curveNormSq γ f ≤ ENNReal.ofReal (ε ^ 2) ∧ r = ‖f z‖}

theorem main :
    ∀ (γ : ℝ → ℂ), IsInteriorCurve γ →
      ∀ z ∈ upperHalfPlane, z ∉ γ '' Icc 0 1 →
        ∃ a ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun ε : ℝ => Real.log (optimalValue γ z ε) / Real.log ε)
            (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  sorry

end OMA.S_arxiv_1812_05715

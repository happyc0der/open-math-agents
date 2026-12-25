import Mathlib

/-!
# The tightest knot is not necessarily the smallest

Source: https://arxiv.org/abs/2111.08218 (Alexander R. Klotz, *The tightest knot is not
necessarily the smallest*, arXiv v1, 16 November 2021).
Credit: @happyc0der

## The claim

Abstract: *In this note, we attempt to find counterexamples to the conjecture that the ideal form
of a knot, that which minimizes its contour length while respecting a no-overlap constraint, also
minimizes the volume of the knot, as determined by its convex hull.*

Introduction: *the ropelength of a knot, which is the minimum contour length of a knot
represented by a tube of unit radius that cannot overlap with itself. The embedding of a knot
that minimizes contour length is known as ideal.* The question comes from Klotz and Maldonado,
*The ropelength of complex knots* (J. Phys. A 2021, arXiv 2108.01857), last paragraph: *is the
ropelength minimizing configuration of a knot the same as that which minimizes the volume of its
convex hull?*

`main` states the conjecture in its affirmative form: for every knot type, every ideal
configuration has the least tube hull volume among all configurations of that knot type whose
unit tube does not overlap itself. As in the abstract, only this direction is asserted (ideal
implies least volume); that every volume minimizer is ideal is not part of `main`. The source
expects the answer no (see Status), so a disproof of `main` is the expected resolution; a proof
of `main` would show that the tightest knot is always the smallest.

## Modelling choices

* Curves. A knot is a closed curve in three-space, `EuclideanSpace ℝ (Fin 3)` with its
  Euclidean metric, given by a continuous 1-periodic map `γ : ℝ → ℝ³` that is injective on
  `[0, 1)` (an embedding of the circle) and rectifiable (finite total variation over one period).
  Its length is that total variation, `eVariationOn γ (Set.Icc 0 1)`, the length of the image
  curve. Ropelength is a notion for rectifiable curves; the rectifiable closed curves of positive
  thickness are exactly the simple closed curves with C^{1,1} arclength parametrization
  (Gonzalez, Maddocks, Schuricht, von der Mosel, Calc. Var. 2002).
* Thickness. The thickness of a curve is the Gonzalez and Maddocks thickness (PNAS 1999; also
  Cantarella, Kusner, Sullivan, Invent. Math. 2002): the infimum of the circumradius `R x y z`
  over all triples of pairwise distinct points of the curve. `R` is given by the law of sines,
  `R x y z = dist x z / (2 sin ∠ x y z)`, computed in `ENNReal`, so a collinear triple (angle 0
  or π, sine 0) gives `⊤`. For C^{1,1} curves the thickness is the normal injectivity radius, so
  thickness at least 1 says exactly that the tube of radius 1 about the curve (the union of its
  normal disks of radius 1) does not overlap itself: the source's unit tube with no-overlap
  constraint.
* Knot type. Two curves have the same knot type when their images are ambient isotopic in
  three-space: a family `H t` (`t` in `[0, 1]`) of homeomorphisms of three-space, jointly
  continuous in `(t, x)` together with their inverses, with `H 0` the identity and `H 1` mapping
  one image onto the other. This is the usual equivalence of tame knots, and curves of positive
  thickness are tame. Mirror images are different knot types for chiral knots; this is harmless,
  as a reflection preserves length, thickness and volume.
* Ideal. A curve is ideal when its thickness is at least 1 and its length is at most that of
  every curve of the same knot type with thickness at least 1. Length and thickness scale by the
  same factor, so these are the ropelength (length over thickness) minimizers of the source,
  scaled to unit thickness. Every knot type has one (Cantarella, Kusner, Sullivan 2002;
  Gonzalez, Maddocks, Schuricht, von der Mosel 2002).
* Volume. The source (Introduction) calls the volume of a knot ambiguous and measures two convex
  hull volumes: that of the bare central curve (point hull) and that of the thick tube (tube
  hull). `main` uses the tube hull: the Lebesgue volume of the convex hull of the closed
  1-neighbourhood `Metric.cthickening 1` of the curve, which for a curve of thickness at least 1
  is the solid unit tube (the source approximates this hull numerically by the convex hull of
  rings of 20 points around each vertex, in the plane normal to the curve). Reasons: the
  abstract speaks of the volume of the knot, and the
  conclusion calls the tube hull counterexample (8_19) definitive and the central-curve ones
  *partial counterexamples, minimizing the convex hull volume of the central curve but not the
  thick tube*. The point hull variant would use `volume (convexHull ℝ (Set.range K.γ))`; it is
  not part of `main`, since adding it as a second conjunct would turn the partial
  counterexamples into full ones.
* Comparison class. The tube hull volume of an ideal curve is compared with that of every curve
  of the same knot type with thickness at least 1 (unit tube without overlap), the
  configurations the source anneals through. Asking for thickness exactly 1 gives an equivalent
  statement: shrinking a curve of thickness `τ > 1` by the factor `1 / τ` about a point of its
  convex hull keeps its knot type, makes its thickness 1, and does not increase its tube hull
  volume.
* Every ideal configuration. The source speaks of the ideal form as if it were unique; whether
  the ideal configurations of a knot type are unique up to rigid motion is not known. `main`
  asks that every ideal configuration minimize the volume, as the source's own test does: its
  Introduction presents a three-component Hopf chain with two ideal configurations of different
  volume as showing that a ropelength-minimizing configuration does not necessarily minimize
  volume, and then looks for non-ideal configurations with less volume than an ideal one. Under
  the weaker reading (some ideal configuration minimizes the volume), a refutation would also
  have to exclude all other ideal configurations.

## Status

Open. The source gives numerical evidence against `main`, not a proof. Annealing polygonal knots
with the ropelength program Ridgerunner, it finds a non-ideal global minimum of the tube hull
volume for 8_19 = T(4,3), and non-ideal minima of the point hull volume for 5_2, 6_1, 6_2, 7_1,
7_4, 8_19 and 10_124. It stresses that this assumes the annealed configurations are close to the
true ideal ones, an assumption that cannot be relaxed until proven lower bounds on ropelength are
much stronger (for 7_1, proven lower bound 29.3, best measured upper bound 61.4). To our
knowledge no ideal configuration of a nontrivial knot is known exactly.
-/

namespace OMA.S_arxiv_2111_08218

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A knot: a closed curve in three-space, given by a continuous 1-periodic map that is injective
on one period `[0, 1)` (an embedding of the circle) and rectifiable. -/
structure KnotCurve where
  /-- the parametrization -/
  γ : ℝ → E3
  continuous : Continuous γ
  periodic : Function.Periodic γ 1
  injOn : Set.InjOn γ (Set.Ico 0 1)
  rectifiable : eVariationOn γ (Set.Icc 0 1) ≠ ⊤

/-- The length of the curve: total variation over one period. -/
noncomputable def KnotCurve.length (K : KnotCurve) : ENNReal :=
  eVariationOn K.γ (Set.Icc 0 1)

/-- The circumradius of three points by the law of sines, `dist x z / (2 sin ∠ x y z)`, where
`∠ x y z` is the angle at `y`. In `ENNReal`, so collinear distinct points give `⊤`. -/
noncomputable def circumradius (x y z : E3) : ENNReal :=
  ENNReal.ofReal (dist x z) / ENNReal.ofReal (2 * Real.sin (EuclideanGeometry.angle x y z))

/-- The Gonzalez and Maddocks thickness of a curve: the infimum of the circumradius over all
triples of pairwise distinct points of the curve. -/
noncomputable def KnotCurve.thickness (K : KnotCurve) : ENNReal :=
  ⨅ (x ∈ Set.range K.γ) (y ∈ Set.range K.γ) (z ∈ Set.range K.γ)
    (_ : x ≠ y ∧ y ≠ z ∧ x ≠ z), circumradius x y z

/-- `A` and `B` are ambient isotopic: some family `H t`, `t ∈ [0, 1]`, of homeomorphisms of
three-space, jointly continuous with their inverses, starts at the identity and ends with a map
carrying `A` onto `B`. -/
def AmbientIsotopic (A B : Set E3) : Prop :=
  ∃ H : unitInterval → (E3 ≃ₜ E3),
    Continuous (fun p : unitInterval × E3 => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × E3 => (H p.1).symm p.2) ∧
    H 0 = Homeomorph.refl E3 ∧ H 1 '' A = B

/-- Two curves have the same knot type: their images are ambient isotopic. -/
def KnotCurve.SameType (K L : KnotCurve) : Prop :=
  AmbientIsotopic (Set.range K.γ) (Set.range L.γ)

/-- The tube of radius 1 about the curve does not overlap itself: thickness at least 1. -/
def KnotCurve.Admissible (K : KnotCurve) : Prop :=
  1 ≤ K.thickness

/-- An ideal configuration: thickness at least 1, and no curve of the same knot type with
thickness at least 1 is shorter. -/
def KnotCurve.IsIdeal (K : KnotCurve) : Prop :=
  K.Admissible ∧ ∀ L : KnotCurve, K.SameType L → L.Admissible → K.length ≤ L.length

/-- The tube hull volume: the volume of the convex hull of the closed unit neighbourhood of the
curve (the solid unit tube when the thickness is at least 1). -/
noncomputable def KnotCurve.tubeHullVolume (K : KnotCurve) : ENNReal :=
  MeasureTheory.volume (convexHull ℝ (Metric.cthickening 1 (Set.range K.γ)))

/-- The conjecture tested by the source, affirmative form: every ideal configuration of a knot
has the least tube hull volume among all configurations of its knot type whose unit tube does not
overlap itself. The source expects this to be false (8_19), so a disproof is expected. -/
theorem main :
    ∀ K : KnotCurve, K.IsIdeal →
      ∀ L : KnotCurve, K.SameType L → L.Admissible →
        K.tubeHullVolume ≤ L.tubeHullVolume := by
  sorry

end OMA.S_arxiv_2111_08218

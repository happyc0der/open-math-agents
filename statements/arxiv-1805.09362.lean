import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Condition Q′ for circle actions on Alexandrov 3-spaces of curvature at least 1

Conjecture of John Harvey and Catherine Searle, from the abstract of the source: the additional
condition on the infinitesimal geometry near fixed points assumed in their classification of
positively curved Alexandrov 4-spaces with an isometric circle action (Theorem 1.4) is always
satisfied. That condition is Condition Q (Definition 1.3): at every isolated fixed point the
isotropy action satisfies Condition Q′ (Definition 1.2). An isometric circle action on a
3-dimensional Alexandrov space Σ with curv ≥ 1 satisfies Condition Q′ if it is fixed-point-free
and (1) Σ/T¹ is small; (2) the double branched cover of Σ/T¹ over any two points corresponding
to finite isotropy is small; (3) if there are three components of finite isotropy, then
diam(Σ/T¹) ≤ π/4. A space is small if its 3-extent is at most π/3 (Definition 3.2), the
q-extent being the maximum over q points of the average of their pairwise distances
(Section 3.1).

`main` states Condition Q′ for every continuous, isometric, effective, fixed-point-free circle
action on a compact metric space of Hausdorff dimension 3 with curvature at least 1. This is the
4-dimensional statement: the spherical suspension of such a space Σ is a 4-dimensional
Alexandrov space with curv ≥ 1, its poles are isolated fixed points of the suspended action,
and the space of directions at a pole is Σ with the given action as isotropy action.
Conversely, by the equivariant conical neighbourhood theorem, the isotropy action at an isolated
fixed point of an isometric circle action on an Alexandrov 4-space is a fixed-point-free
isometric action on the space of directions, a compact 3-dimensional space with curv ≥ 1. The
source assumes throughout that actions are effective (Section 2.2), and an ineffective action
factors through an effective one with the same orbits.

Conventions: Σ/T¹ is Σ with the orbit distance `orbitDist`, the quotient metric of the
isometric action, and `orbitExtent q` is its q-extent, so `orbitExtent 2` is its diameter. The
points of finite isotropy are those with nontrivial stabilizer (`IsExceptional`), a finite
cyclic group for a fixed-point-free action. Their orbits are isolated points of Σ/T¹, so the
components of finite isotropy are these orbits and (3) applies when there are exactly three of
them. `IsDoubleBranchedCover` describes the double branched cover over two orbits, which it
determines up to isometry (see its docstring).

Source: https://ems.press/content/serial-article-files/26639 (Documenta Math. 26 (2021),
Definitions 1.2, 1.3 and 3.2)
Preprint: https://arxiv.org/abs/1805.09362
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Correction: the earlier version stated Conjecture 7.3 of the source, a comparison of the extents
of Σ/T¹ with those of the round quotient (S³(1)/Γ)/T¹, which the source offers only as a
stronger statement that would imply that Condition Q′ always holds. It is not the condition
assumed in Theorem 1.4, and a counterexample to it would not give an action violating
Condition Q. `main` now states Condition Q′ itself: the round model (`Ambient`, `Sphere`,
`IsRoundQuotient` and the data `Γ`, `π`, `Y`, `e`) is removed, effectiveness is assumed as in
the source, and `extent`, `IsExceptional` and `IsDoubleBranchedCover` are added, while
`HasSphericalLowerComparison`, `orbitDist` and `orbitExtent` are unchanged.
-/

namespace OMA.S_arxiv_1805_09362

open scoped BigOperators
open Set

/-- Curvature at least 1 for a compact three-dimensional Alexandrov space.
The vertex-to-opposite-side comparison uses spherical geodesic interpolation
and is written in terms of cosines. -/
def HasSphericalLowerComparison (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (g s) (g t) = |s - t|) ∧
  (∀ x y : X, dist x y ≤ Real.pi) ∧
  ∀ x y z w : X, 0 < dist x y →
    dist x y + dist y z + dist z x < 2 * Real.pi →
    dist x w + dist w y = dist x y →
    Real.cos (dist z w) * Real.sin (dist x y) ≤
      Real.sin (dist w y) * Real.cos (dist z x) +
      Real.sin (dist x w) * Real.cos (dist z y)

noncomputable def orbitDist {X : Type*} [MetricSpace X] [MulAction Circle X]
    (x y : X) : ℝ :=
  sInf (Set.range fun t : Circle => dist x (t • y))

/-- The supremum over representatives of q-tuples of orbits equals the
maximum defining the extent on the compact orbit space. -/
noncomputable def orbitExtent {X : Type*} [MetricSpace X] [MulAction Circle X]
    (q : ℕ) : ℝ :=
  sSup (Set.range fun x : Fin q → X =>
    (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (x i) (x j)) /
      (q.choose 2 : ℝ))

/-- The q-extent of a metric space: the supremum over q-tuples of points of the average of the
pairwise distances, which on a compact space is the maximum defining the extent. -/
noncomputable def extent (Z : Type*) [MetricSpace Z] (q : ℕ) : ℝ :=
  sSup (Set.range fun z : Fin q → Z =>
    (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), dist (z i) (z j)) /
      (q.choose 2 : ℝ))

/-- `x` has nontrivial isotropy. For a fixed-point-free circle action its stabilizer is then a
nontrivial finite cyclic group: these are the points of finite isotropy of the source, on the
exceptional orbits. -/
def IsExceptional {X : Type*} [MulAction Circle X] (x : X) : Prop :=
  ∃ t : Circle, t ≠ 1 ∧ t • x = x

/-- `Z` with the involution `ι` and the map `p` is the double branched cover of the orbit space
`(X, orbitDist)` over the orbits of `x₁` and `x₂`: `Z` is a compact geodesic metric space, `ι` is
an isometric involution of `Z` whose fixed points are exactly `z₁ ≠ z₂`, the complement of
`{z₁, z₂}` is connected, and `z ↦` the orbit of `p z` induces an isometry from `Z/ι`, with the
quotient distance `min (dist z z') (dist z (ι z'))`, onto the orbit space, sending `z₁` and `z₂`
to the orbits of `x₁` and `x₂`. The standard double branched cover with its length metric has
all these properties. When the orbit space is a 2-sphere, as for every fixed-point-free circle
action on a positively curved 3-space, they determine `Z` up to isometry: off `z₁` and `z₂` the
map to the orbit space is a connected 2-sheeted covering of a sphere minus two points, hence the
unique one, and a local isometry, so the geodesic metric of `Z` is the lifted length metric. -/
def IsDoubleBranchedCover {X : Type*} [MetricSpace X] [MulAction Circle X] (x₁ x₂ : X)
    (Z : Type*) [MetricSpace Z] (ι : Z → Z) (p : Z → X) (z₁ z₂ : Z) : Prop :=
  CompactSpace Z ∧
  (∀ a b : Z, ∃ g : ℝ → Z, g 0 = a ∧ g (dist a b) = b ∧
    ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|) ∧
  Isometry ι ∧ (∀ z : Z, ι (ι z) = z) ∧
  z₁ ≠ z₂ ∧ (∀ z : Z, ι z = z ↔ z = z₁ ∨ z = z₂) ∧
  IsConnected ({z₁, z₂}ᶜ : Set Z) ∧
  (∀ z z' : Z, orbitDist (p z) (p z') = min (dist z z') (dist z (ι z'))) ∧
  (∀ x : X, ∃ z : Z, ∃ t : Circle, t • p z = x) ∧
  (∃ t : Circle, t • p z₁ = x₁) ∧ (∃ t : Circle, t • p z₂ = x₂)

/-- Condition Q′ holds for every continuous, isometric, effective, fixed-point-free circle action
on a compact Alexandrov 3-space `X` with curv ≥ 1: (1) the orbit space has 3-extent at most π/3;
(2) for any two points of finite isotropy in distinct orbits, the double branched cover of the
orbit space over their orbits has 3-extent at most π/3; (3) if there are exactly three orbits of
finite isotropy, the orbit space has diameter at most π/4. -/
theorem main :
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X]
      [MulAction Circle X] [ContinuousSMul Circle X],
      dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
      (∀ t : Circle, Isometry (fun x : X => t • x)) →
      (∀ t : Circle, t ≠ 1 → ∃ x : X, t • x ≠ x) →
      (∀ x : X, ∃ t : Circle, t • x ≠ x) →
      orbitExtent (X := X) 3 ≤ Real.pi / 3 ∧
      (∀ x₁ x₂ : X, IsExceptional x₁ → IsExceptional x₂ → (∀ t : Circle, t • x₁ ≠ x₂) →
        ∀ (Z : Type*) [MetricSpace Z] (ι : Z → Z) (p : Z → X) (z₁ z₂ : Z),
          IsDoubleBranchedCover x₁ x₂ Z ι p z₁ z₂ → extent Z 3 ≤ Real.pi / 3) ∧
      ((∃ a b c : X, IsExceptional a ∧ IsExceptional b ∧ IsExceptional c ∧
          (∀ t : Circle, t • a ≠ b) ∧ (∀ t : Circle, t • a ≠ c) ∧ (∀ t : Circle, t • b ≠ c) ∧
          ∀ x : X, IsExceptional x → ∃ t : Circle, t • a = x ∨ t • b = x ∨ t • c = x) →
        orbitExtent (X := X) 2 ≤ Real.pi / 4) := by
  sorry

end OMA.S_arxiv_1805_09362

import Mathlib

/-!
# Dimension of Alexandrov space which is homeomorphic to a manifold

Source: https://mathoverflow.net/questions/340075
Credit: @happyc0der

## The question (asv, MathOverflow 340075), quoted

Let M^n be a smooth manifold of dimension n. Let M given a metric with curvature bounded below
in the sense of Alexandrov which induces the original topology of M.
It is true that the dimension of M is equal to n in the sense of the theory of Alexandrov
spaces, namley for any δ>0 there exist (n,δ)-strained points, and for some δ>0 there are no
(n+1,δ)-strained points.
At the moment I am particularly interested in the case n=2 (the case n=1 is trivial).

In the comments the asker stresses that a maximal m with m-strained points but no
(m+1)-strained points might not exist (the space might be infinite dimensional in this sense);
the strained points are those of Burago, Burago and Ivanov (BBI), A course in metric geometry,
Section 10.8 (Proposition 10.8.15 and Corollary 10.8.23 are cited in the comments).

## Which direction `main` asserts

The only answer (Petrunin) says yes: if the strainer dimension is finite, the claim is in
Burago, Gromov and Perelman (BGP), A. D. Alexandrov spaces with curvature bounded below (1992);
if it were infinite, the space would have infinite topological dimension by Theorem 15.6 of
Alexander, Kapovitch and Petrunin (AKP), Alexandrov geometry: foundations (arXiv 1903.08539),
which an n-manifold cannot have. `main` asserts this positive answer, for every n (n = 0
included, where it is trivial). A disproof of `main` would answer the question in the negative.

## Modelling choices

* Manifold: `ChartedSpace (EuclideanSpace ℝ (Fin n)) M` with `IsManifold (𝓡 n) ∞ M`, a smooth
  n-manifold without boundary, and `Nonempty M`. The charts live on the topology of the metric
  space structure of `M`; this encodes that the metric induces the original topology of `M`.
* Alexandrov space conventions (the title speaks of an Alexandrov space; BGP, BBI, AKP): the
  metric is a length metric (`IsLengthSpace`: any two points are joined by paths of length at
  most their distance plus any ε > 0; the length of a path is the total variation
  `eVariationOn` of the path on the unit interval) and it is complete (`CompleteSpace M`).
  Local compactness, also assumed by BGP, is automatic for a manifold. No finiteness of any
  dimension (Hausdorff or strainer) is assumed: a possibly infinite strainer dimension is
  exactly the concern of the asker.
* Model angle (`modelAngle κ a b c`, written `∡̃κ{a; b, c}` in AKP): the angle opposite to the
  side of length `a` of a triangle with side lengths `a, b, c` in the model plane of constant
  curvature κ (Euclidean plane, sphere of radius 1/√κ, hyperbolic plane of curvature κ), by the
  law of cosines in the three cases.
* Comparison angle (`cmpAngle κ p x y`, written `∡̃κ(p; x, y)` in AKP): the model angle at the
  vertex `p` of the triple `p, x, y`. Following AKP Section 6B it is defined
  (`CmpAngleDefined κ p x y`) exactly when `x ≠ p`, `y ≠ p` and, for κ > 0, the perimeter of
  `p, x, y` is less than 2π/√κ. Then the model triangle exists, is unique, and `cmpAngle` is
  its angle at `p`, a number in [0, π].
* Curvature bounded below by κ in the sense of Alexandrov (`CurvGE κ M`): the local four-point
  (quadruple) comparison of BGP, in the form of AKP Definition 8.2(b) (locally CBB(κ)): every
  point has a neighborhood `U` such that for all `p, x, y, z ∈ U` the sum of the comparison
  angles `∡̃κ(p; x, y) + ∡̃κ(p; y, z) + ∡̃κ(p; z, x)` is at most 2π, unless one of them is
  undefined. As any smaller neighborhood also works, and the comparison angles of nearby
  points distinct from `p` are always defined, the convention for undefined angles does not
  matter for this hypothesis. By the globalization theorem (AKP 8.31) the hypotheses make `M` a
  complete length CBB(κ) space, the setting of AKP Theorem 15.6.
* Strained points (`IsStrained κ n δ p`), as in BGP and BBI Definition 10.8.9, with
  κ-comparison angles for the same κ as in the curvature hypothesis: there are n pairs of
  points `(a i, b i)` with `∡̃κ(p; a i, b i) > π - δ` for all `i`, and
  `∡̃κ(p; a i, a j) > π/2 - δ`, `∡̃κ(p; b i, b j) > π/2 - δ` and `∡̃κ(p; a i, b j) > π/2 - δ`
  for all `i ≠ j`. Each comparison angle used is required to be defined (in particular all
  `a i, b i` differ from `p`), since a comparison angle is only meaningful then.
-/

namespace OMA.S_mo_340075

universe u

open scoped Manifold ContDiff

/-- The model angle `∡̃κ{a; b, c}`: the angle opposite to the side of length `a` (that is, the
angle between the sides of lengths `b` and `c`) of a triangle with side lengths `a, b, c` in the
model plane of constant curvature `κ`, computed by the law of cosines. It is meaningful when
`b, c > 0`, `a, b, c` satisfy the triangle inequality and, for `κ > 0`, `a + b + c < 2π/√κ`. -/
noncomputable def modelAngle (κ a b c : ℝ) : ℝ :=
  if κ = 0 then
    Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))
  else if 0 < κ then
    Real.arccos ((Real.cos (Real.sqrt κ * a) -
        Real.cos (Real.sqrt κ * b) * Real.cos (Real.sqrt κ * c)) /
      (Real.sin (Real.sqrt κ * b) * Real.sin (Real.sqrt κ * c)))
  else
    Real.arccos ((Real.cosh (Real.sqrt (-κ) * b) * Real.cosh (Real.sqrt (-κ) * c) -
        Real.cosh (Real.sqrt (-κ) * a)) /
      (Real.sinh (Real.sqrt (-κ) * b) * Real.sinh (Real.sqrt (-κ) * c)))

section Angles

variable {X : Type*} [MetricSpace X]

/-- The comparison angle `∡̃κ(p; x, y)` is defined (AKP, Section 6B): `x` and `y` differ from
`p` and, when `κ > 0`, the perimeter of the triple `p, x, y` is less than `2π/√κ`, the length of
a great circle of the model sphere. -/
def CmpAngleDefined (κ : ℝ) (p x y : X) : Prop :=
  x ≠ p ∧ y ≠ p ∧ (0 < κ → dist p x + dist p y + dist x y < 2 * Real.pi / Real.sqrt κ)

/-- The comparison angle `∡̃κ(p; x, y)`: the angle at the vertex corresponding to `p` of the
triangle in the model plane of curvature `κ` with the same side lengths as `p, x, y`. It is only
used where `CmpAngleDefined κ p x y` holds. -/
noncomputable def cmpAngle (κ : ℝ) (p x y : X) : ℝ :=
  modelAngle κ (dist x y) (dist p x) (dist p y)

/-- The comparison angle `∡̃κ(p; x, y)` is defined and greater than `θ`. -/
def CmpAngleGT (κ θ : ℝ) (p x y : X) : Prop :=
  CmpAngleDefined κ p x y ∧ θ < cmpAngle κ p x y

/-- `p` is an `(n, δ)`-strained point (BGP; BBI Definition 10.8.9): there are `n` pairs of points
`(a i, b i)` with `∡̃κ(p; a i, b i) > π - δ` for all `i`, and `∡̃κ(p; a i, a j) > π/2 - δ`,
`∡̃κ(p; b i, b j) > π/2 - δ`, `∡̃κ(p; a i, b j) > π/2 - δ` for all `i ≠ j`, all these
comparison angles being defined. -/
def IsStrained (κ : ℝ) (n : ℕ) (δ : ℝ) (p : X) : Prop :=
  ∃ a b : Fin n → X,
    (∀ i, CmpAngleGT κ (Real.pi - δ) p (a i) (b i)) ∧
    (∀ i j, i ≠ j →
      CmpAngleGT κ (Real.pi / 2 - δ) p (a i) (a j) ∧
      CmpAngleGT κ (Real.pi / 2 - δ) p (b i) (b j) ∧
      CmpAngleGT κ (Real.pi / 2 - δ) p (a i) (b j))

end Angles

/-- A length space: the distance between two points is the infimum of the lengths of the paths
joining them. The length of a path `γ` is the total variation of `γ` on the unit interval. -/
def IsLengthSpace (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x y : Y, ∀ ε : ℝ, 0 < ε → ∃ γ : Path x y,
    eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal (dist x y + ε)

/-- Curvature bounded below by `κ` in the sense of Alexandrov (locally CBB(κ), AKP Definition
8.2(b); the quadruple condition of BGP): every point has a neighborhood `U` such that every
quadruple `p, x, y, z` of points of `U` satisfies the four-point comparison
`∡̃κ(p; x, y) + ∡̃κ(p; y, z) + ∡̃κ(p; z, x) ≤ 2π`, unless one of these comparison angles is
undefined. -/
def CurvGE (κ : ℝ) (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ q : Y, ∃ U ∈ nhds q, ∀ p ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
    CmpAngleDefined κ p x y → CmpAngleDefined κ p y z → CmpAngleDefined κ p z x →
      cmpAngle κ p x y + cmpAngle κ p y z + cmpAngle κ p z x ≤ 2 * Real.pi

/-- Positive answer to MathOverflow 340075: if a nonempty smooth `n`-manifold carries a complete
length metric inducing its topology, with curvature bounded below by `κ` in the sense of
Alexandrov, then its dimension in the sense of strainers is exactly `n`: for every `δ > 0`
some point is `(n, δ)`-strained, and for some `δ > 0` no point is `(n + 1, δ)`-strained. -/
theorem main : ∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompleteSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (κ : ℝ),
    IsLengthSpace M → CurvGE κ M →
      (∀ δ : ℝ, 0 < δ → ∃ p : M, IsStrained κ n δ p) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p : M, ¬ IsStrained κ (n + 1) δ p) := by
  sorry

end OMA.S_mo_340075

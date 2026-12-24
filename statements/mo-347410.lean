import Mathlib

/-!
# Existence of a symplectic form in a given class for the product of Riemann surfaces

Source: https://mathoverflow.net/questions/347410 (asked by Hwang, 2 December 2019).
The post has no answers and no comments.

The question. Let M = Σ₁ × Σ₂, where Σᵢ is a compact Riemann surface of genus gᵢ ≥ 2, and let
πᵢ be the projection to the i-th factor. Take classes xᵢ, yᵢ ∈ H¹(Σᵢ; ℝ) with xᵢ ∪ yᵢ ≠ 0 and
put a = π₁*x₁ ∪ π₂*x₂ + π₁*y₁ ∪ π₂*y₂ ∈ H²(M; ℝ). Does a represent a symplectic form on M?
The asker recalls that a symplectic class a on a closed 2n-manifold has aⁿ ≠ 0, that this is not
sufficient in general (the connected sum of two copies of CP² is an example), that M carries
product symplectic forms, and asks whether M has exotic symplectic forms. Here
a² = -2 π₁*(x₁ ∪ y₁) ∪ π₂*(x₂ ∪ y₂) ≠ 0 (a direct computation, not in the source), so the
necessary condition holds.

Direction. The theorem main asserts the negative answer for every such choice: no class a of
this form is represented by a symplectic form. A disproof of main exhibits compact Riemann
surfaces of genus at least two, classes xᵢ, yᵢ with xᵢ ∪ yᵢ ≠ 0 and a symplectic form
representing the corresponding a, which answers the question with yes.

Evidence for this direction (not in the source, and not checked against a published account;
it uses Seiberg-Witten theory, which Mathlib lacks). M is a minimal complex surface of general
type with b⁺ = 2 g₁ g₂ + 1 > 1. Let ω be a symplectic form on M, inducing either orientation,
with canonical class K. By Taubes, K is a Seiberg-Witten basic class (The Seiberg-Witten
invariants and symplectic forms, Math. Res. Lett. 1 (1994)), and the Poincaré dual of K is
represented by an embedded symplectic surface, nonempty unless K is torsion, so K · [ω] > 0
unless K is torsion (SW ⇒ Gr: from the Seiberg-Witten equations to pseudo-holomorphic curves,
J. Amer. Math. Soc. 9 (1996); see also More constraints on symplectic forms from Seiberg-Witten
invariants, Math. Res. Lett. 2 (1995)). By Witten (Monopoles and four-manifolds, Math. Res.
Lett. 1 (1994)), the basic classes of M with its complex orientation are ±K_M, where
K_M = π₁*K₁ + π₂*K₂ has degrees 2g₁ - 2 and 2g₂ - 2 on the factors; the reversed orientation
reduces to this case through id × r, where r is an orientation reversing diffeomorphism of Σ₂.
So K lies in H²⊗H⁰ ⊕ H⁰⊗H² and is not torsion, while K · a = 0 for every a in H¹⊗H¹. Hence
no class in H¹⊗H¹ is represented by a symplectic form.

Modelling choices.
- A compact Riemann surface is a compact connected Hausdorff space X with an atlas modelled on
  ℂ whose transition maps are holomorphic (ChartedSpace ℂ X and IsManifold 𝓘(ℂ) ω X).
  Second countability follows from compactness. The surfaces live in Type.
- Genus at least two (GenusAtLeastTwo): X is homeomorphic neither to the unit sphere of ℝ³ nor
  to the torus (ℝ/ℤ)². By the classification of closed orientable surfaces, a compact connected
  Riemann surface is homeomorphic to the sphere exactly when its genus is 0 and to the torus
  exactly when its genus is 1.
- Mathlib has no de Rham cohomology, so classes are represented by closed forms. A smooth real
  k-form on X (SurfaceForm k X) is given by its coefficients in the charts chartAt x: for each
  x, a smooth map from the chart target to the real alternating k-forms on ℂ = ℝ², such that
  the coefficient in the chart of x at z equals the coefficient in the chart of y at τ z,
  composed with the real derivative of τ at z, where τ = chartAt y ∘ (chartAt x)⁻¹ is the
  transition map (pullback rule). Such families are exactly the smooth k-forms on X. The map
  transition x y extends τ to all of ℂ by the values of the charts outside their domains; this
  does not change its derivative at points of the overlap, which is open.
- Forms on X₁ × X₂ (ProductForm) are given the same way in the product charts
  chartAt x₁ × chartAt x₂, with values in ℂ × ℂ = ℝ⁴. These are the charts of Mathlib's product
  manifold, written out here to avoid the type synonym ModelProd.
- Closed means that Mathlib's exterior derivative extDeriv of the coefficients vanishes on every
  chart target. Exact means that on every chart target the coefficients are extDeriv of the
  coefficients of a smooth form of one degree less.
- By the de Rham isomorphism, H^k(M; ℝ) is the space of closed smooth k-forms modulo exact ones,
  with the cup product given by the wedge product and πᵢ* by pullback of forms. So the classes
  xᵢ, yᵢ are represented by closed 1-forms αᵢ, βᵢ on Σᵢ, the condition xᵢ ∪ yᵢ ≠ 0 says that
  αᵢ ∧ βᵢ is not exact, and a is the class of π₁*α₁ ∧ π₂*α₂ + π₁*β₁ ∧ π₂*β₂ (classRep), whose
  coefficients in a product chart are those of αᵢ, βᵢ composed with the coordinate projections
  of ℂ × ℂ. Every class has a closed representative and both conditions depend only on the
  classes, so quantifying over closed 1-forms is quantifying over classes.
- wedge is the wedge product of 1-covectors, (α ∧ β)(v, w) = α(v) β(w) - α(w) β(v). Another
  normalisation would rescale a by a nonzero constant, which does not change the answer.
- A symplectic form is a smooth closed 2-form σ on M that is nondegenerate at every point: for
  every nonzero v there is w with σ(v, w) ≠ 0, in every product chart (transition maps have
  invertible derivatives). It represents a when σ - classRep is exact. As in the source, no
  orientation condition is imposed on σ.
-/

namespace OMA.S_mo_347410

open scoped Manifold ContDiff

/-- The transition map from the chart at x to the chart at y of a space modelled on ℂ, defined
on all of ℂ (only its values near points of the overlap of the two charts matter). -/
noncomputable def transition {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (x y : X) :
    ℂ → ℂ :=
  fun w => chartAt ℂ y ((chartAt ℂ x).symm w)

/-- A smooth real differential k-form on a Riemann surface X, given by its coefficients in the
charts chartAt x: smooth maps from the chart targets to real alternating k-forms on ℂ = ℝ² that
agree under pullback by the transition maps. -/
structure SurfaceForm (k : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The coefficient of the form in the chart chartAt x, at a point of the chart target. -/
  form : X → ℂ → ℂ [⋀^Fin k]→L[ℝ] ℝ
  /-- The coefficients are smooth on the chart targets. -/
  smooth : ∀ x : X, ContDiffOn ℝ ∞ (form x) (chartAt ℂ x).target
  /-- The coefficients in two charts are related by pullback along the transition map. -/
  compatible : ∀ (x y : X) (z : ℂ), z ∈ (chartAt ℂ x).target →
    (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
    (form y (transition x y z)).compContinuousLinearMap (fderiv ℝ (transition x y) z) = form x z

section Product

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [ChartedSpace ℂ X₁]
  [TopologicalSpace X₂] [ChartedSpace ℂ X₂]

/-- The target of the product chart chartAt x.1 × chartAt x.2 at a point x of X₁ × X₂. -/
def prodTarget (x : X₁ × X₂) : Set (ℂ × ℂ) :=
  (chartAt ℂ x.1).target ×ˢ (chartAt ℂ x.2).target

/-- The transition map from the product chart at x to the product chart at y. -/
noncomputable def prodTransition (x y : X₁ × X₂) : ℂ × ℂ → ℂ × ℂ :=
  fun w => (transition x.1 y.1 w.1, transition x.2 y.2 w.2)

end Product

/-- A smooth real differential k-form on X₁ × X₂, given by its coefficients in the product
charts: smooth maps from the product chart targets to real alternating k-forms on ℂ × ℂ = ℝ⁴
that agree under pullback by the transition maps. -/
structure ProductForm (k : ℕ) (X₁ X₂ : Type) [TopologicalSpace X₁] [ChartedSpace ℂ X₁]
    [TopologicalSpace X₂] [ChartedSpace ℂ X₂] where
  /-- The coefficient of the form in the product chart at x, at a point of its target. -/
  form : X₁ × X₂ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin k]→L[ℝ] ℝ
  /-- The coefficients are smooth on the product chart targets. -/
  smooth : ∀ x : X₁ × X₂, ContDiffOn ℝ ∞ (form x) (prodTarget x)
  /-- The coefficients in two product charts are related by pullback along the transition map. -/
  compatible : ∀ (x y : X₁ × X₂) (z : ℂ × ℂ), z ∈ prodTarget x →
    (chartAt ℂ x.1).symm z.1 ∈ (chartAt ℂ y.1).source →
    (chartAt ℂ x.2).symm z.2 ∈ (chartAt ℂ y.2).source →
    (form y (prodTransition x y z)).compContinuousLinearMap (fderiv ℝ (prodTransition x y) z) =
      form x z

/-- The wedge product of two real 1-covectors: (α ∧ β)(v, w) = α(v) β(w) - α(w) β(v). -/
noncomputable def wedge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : E [⋀^Fin 1]→L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm α).smulRight β)

/-- A form on a Riemann surface is closed: its exterior derivative vanishes in every chart. -/
def SurfaceForm.Closed {k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (α : SurfaceForm k X) : Prop :=
  ∀ x : X, ∀ z ∈ (chartAt ℂ x).target, extDeriv (α.form x) z = 0

/-- Chart coefficients c of a (k+1)-form on a Riemann surface are exact: they are the exterior
derivative of a smooth k-form on every chart target. -/
def ExactOnSurface {k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c : X → ℂ → ℂ [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ∃ η : SurfaceForm k X, ∀ x : X, ∀ z ∈ (chartAt ℂ x).target, extDeriv (η.form x) z = c x z

section Product

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [ChartedSpace ℂ X₁]
  [TopologicalSpace X₂] [ChartedSpace ℂ X₂]

/-- Product chart coefficients c of a (k+1)-form on X₁ × X₂ are exact: they are the exterior
derivative of a smooth k-form on every product chart target. -/
def ExactOnProduct {k : ℕ} (c : X₁ × X₂ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ∃ η : ProductForm k X₁ X₂, ∀ x : X₁ × X₂, ∀ z ∈ prodTarget x, extDeriv (η.form x) z = c x z

/-- A smooth 2-form on X₁ × X₂ is symplectic: it is closed and nondegenerate at every point. -/
def ProductForm.IsSymplectic (σ : ProductForm 2 X₁ X₂) : Prop :=
  (∀ x : X₁ × X₂, ∀ z ∈ prodTarget x, extDeriv (σ.form x) z = 0) ∧
    ∀ x : X₁ × X₂, ∀ z ∈ prodTarget x, ∀ v : ℂ × ℂ, v ≠ 0 →
      ∃ w : ℂ × ℂ, σ.form x z ![v, w] ≠ 0

/-- The product chart coefficients of the closed 2-form π₁*α₁ ∧ π₂*α₂ + π₁*β₁ ∧ π₂*β₂ on
X₁ × X₂, which represents π₁*x₁ ∪ π₂*x₂ + π₁*y₁ ∪ π₂*y₂ when αᵢ, βᵢ represent xᵢ, yᵢ. -/
noncomputable def classRep (α₁ β₁ : SurfaceForm 1 X₁) (α₂ β₂ : SurfaceForm 1 X₂) :
    X₁ × X₂ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := fun x z =>
  wedge ((α₁.form x.1 z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ))
      ((α₂.form x.2 z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℂ ℂ)) +
    wedge ((β₁.form x.1 z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ))
      ((β₂.form x.2 z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℂ ℂ))

end Product

/-- A compact connected Riemann surface has genus at least two exactly when it is homeomorphic
neither to the 2-sphere nor to the 2-torus (classification of closed orientable surfaces). -/
def GenusAtLeastTwo (X : Type) [TopologicalSpace X] : Prop :=
  IsEmpty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsEmpty (X ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- For compact Riemann surfaces X₁, X₂ of genus at least two and closed 1-forms αᵢ, βᵢ on Xᵢ
with αᵢ ∧ βᵢ not exact (classes xᵢ, yᵢ with xᵢ ∪ yᵢ ≠ 0), no symplectic form on X₁ × X₂ is
cohomologous to π₁*α₁ ∧ π₂*α₂ + π₁*β₁ ∧ π₂*β₂: the class a is never symplectic. This is the
negative answer; a disproof answers the question with yes. -/
theorem main :
    ∀ (X₁ X₂ : Type) [TopologicalSpace X₁] [T2Space X₁] [CompactSpace X₁] [ConnectedSpace X₁]
      [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) ω X₁]
      [TopologicalSpace X₂] [T2Space X₂] [CompactSpace X₂] [ConnectedSpace X₂]
      [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) ω X₂],
      GenusAtLeastTwo X₁ → GenusAtLeastTwo X₂ →
      ∀ (α₁ β₁ : SurfaceForm 1 X₁) (α₂ β₂ : SurfaceForm 1 X₂),
        α₁.Closed → β₁.Closed → α₂.Closed → β₂.Closed →
        ¬ ExactOnSurface (k := 1) (fun x z => wedge (α₁.form x z) (β₁.form x z)) →
        ¬ ExactOnSurface (k := 1) (fun x z => wedge (α₂.form x z) (β₂.form x z)) →
        ¬ ∃ σ : ProductForm 2 X₁ X₂, σ.IsSymplectic ∧
          ExactOnProduct (k := 1) (fun x z => σ.form x z - classRep α₁ β₁ α₂ β₂ x z) := by
  sorry

end OMA.S_mo_347410

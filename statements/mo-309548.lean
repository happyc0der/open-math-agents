import Mathlib

/-!
# Injectivity of exponential chart in a homogeneous space

Source: https://mathoverflow.net/questions/309548
Credit: @happyc0der

The question, verbatim (LaTeX rendered): Let G be a finite-dimensional connected real Lie group
and 𝔤 its Lie algebra. Let exp : 𝔤 → G denote the exponential map. [...] So let G be as above
(i.e., finite-dimensional, real, connected) and let H ⊂ G be a closed subgroup with Lie algebra
𝔥. For simplicity of exposition let us assume that 𝔥 has a complementary subspace 𝔪 in 𝔤 which
is stable under the adjoint action of H. Let M = G/H be the corresponding homogeneous space with
π : G → M the natural surjection. The composition σ = π ∘ exp : 𝔪 → M is a local diffeomorphism
from a neighbourhood of 0 ∈ 𝔪 to a neighbourhood of the identity coset in M. [...] I am
interested in the case that σ is everywhere injective. Question: When is σ injective? In
particular, can I conclude that in that case it is also surjective?

`main` states the positive answer to the second question: whenever σ is injective on 𝔪, it is
surjective onto G/H. A disproof of `main` (a connected Lie group G, a closed subgroup H and an
Ad(H)-stable complement 𝔪 of 𝔥 for which σ is injective but not surjective) answers it no. The
first question (when is σ injective?) asks for a characterisation and is not stated. The source
recalls two known cases of the positive answer: H = {1} (Dixmier and Saito: an injective
exponential map is surjective), and symmetric spaces (Voglaire: there injectivity is equivalent
to bijectivity); it asks about the general reductive case, which is open (no answers).

## Modelling choices

* Lie group. `G` has a topology, a group structure and a charted space structure modelled on a
  finite-dimensional real normed space `E` with the model `𝓘(ℝ, E)` (so no boundary), for which
  multiplication and inversion are C^∞: `LieGroup 𝓘(ℝ, E) ∞ G`, which includes the smooth atlas.
  As in the usual definition of a manifold, `G` is Hausdorff and second countable; both are
  automatic here (a locally Euclidean topological group is Hausdorff, and a connected Lie group
  is σ-compact, hence second countable). `G` is connected. `E` and `G` live in arbitrary
  universes.
* Lie algebra. 𝔤 is Mathlib's `GroupLieAlgebra 𝓘(ℝ, E) G`, the tangent space of `G` at `1` (as
  a real vector space it is `E`). The bracket plays no role in the question.
* Exponential map. Mathlib has no exponential map for a general Lie group, so `exp` is a variable
  subject to `IsLieExp exp`: `exp 0 = 1`, and for every `X` the curve `t ↦ exp (t • X)` is a
  global integral curve (`IsMIntegralCurve`) of the left-invariant vector field
  `mulInvariantVectorField X`, whose value at `1` is `X`. This is the textbook definition (exp X
  is the time-one value of the integral curve through `1` of the left-invariant field of `X`).
  Left-invariant vector fields are complete, so such a map exists; integral curves of a smooth
  vector field on a Hausdorff manifold are unique, so it is unique. Thus `IsLieExp exp` holds
  for exactly one map, the exponential map of `G`.
* Lie algebra of `H`. 𝔥 is `subgroupLieAlgebra exp H`, the span of the set of `X` in 𝔤 with
  `exp (t • X) ∈ H` for every real `t`. For a closed subgroup this set is already a linear
  subspace, and it is the Lie algebra of `H` (closed subgroup theorem), so the span changes
  nothing.
* Complement. 𝔪 is a linear subspace of 𝔤 with `IsCompl 𝔥 𝔪`, that is 𝔥 ∩ 𝔪 = 0 and
  𝔥 + 𝔪 = 𝔤.
* Adjoint action. Ad(h) is `adjoint h`, the derivative at `1` of the conjugation
  `g ↦ h * g * h⁻¹`, a continuous linear map 𝔤 → 𝔤. Stability of 𝔪 under the adjoint action of
  `H` is Ad(h) X ∈ 𝔪 for all h ∈ H and X ∈ 𝔪 (each Ad(h) is invertible, so this is the same as
  Ad(h) 𝔪 = 𝔪 for all h ∈ H).
* Homogeneous space. M = G/H is `G ⧸ H`, the set of left cosets g H, and π is the quotient map
  `QuotientGroup.mk`. σ is `sigmaMap exp H`, the map X ↦ π (exp X), considered on 𝔪.
* Injective and surjective are meant set-theoretically, as in the question: everywhere
  injective is `Set.InjOn (sigmaMap exp H) 𝔪`, and surjective is
  `Set.SurjOn (sigmaMap exp H) 𝔪 Set.univ` (every coset is σ X for some X ∈ 𝔪). No topology on
  G/H is needed.
-/

namespace OMA.S_mo_309548

open scoped Manifold ContDiff

universe u v

/-- `exp` is the exponential map of the Lie group `G`: `exp 0 = 1` and, for every `X` in the Lie
algebra (the tangent space at `1`), the curve `t ↦ exp (t • X)` is a global integral curve of the
left-invariant vector field `mulInvariantVectorField X`, whose value at `1` is `X`. -/
def IsLieExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    (exp : GroupLieAlgebra 𝓘(ℝ, E) G → G) : Prop :=
  exp 0 = 1 ∧ ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
    IsMIntegralCurve (fun t : ℝ => exp (t • X)) (mulInvariantVectorField X)

/-- The Lie algebra 𝔥 of a closed subgroup `H`, as a subspace of the Lie algebra of `G`: the span
of the `X` with `exp (t • X) ∈ H` for every real `t` (for closed `H` this set is already a linear
subspace). -/
noncomputable def subgroupLieAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    (exp : GroupLieAlgebra 𝓘(ℝ, E) G → G) (H : Subgroup G) :
    Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  Submodule.span ℝ {X | ∀ t : ℝ, exp (t • X) ∈ H}

/-- The adjoint action Ad(h) on the Lie algebra: the derivative at `1` of the conjugation
`g ↦ h * g * h⁻¹`. -/
noncomputable def adjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] (h : G) :
    GroupLieAlgebra 𝓘(ℝ, E) G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) 1

/-- The map σ = π ∘ exp from the Lie algebra to the coset space `G ⧸ H` (left cosets `g H`):
`X ↦ (exp X) H`. -/
def sigmaMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    (exp : GroupLieAlgebra 𝓘(ℝ, E) G → G) (H : Subgroup G) :
    GroupLieAlgebra 𝓘(ℝ, E) G → G ⧸ H :=
  fun X => (exp X : G ⧸ H)

/-- MathOverflow 309548, positive answer: for a connected finite-dimensional real Lie group `G`
with exponential map `exp`, a closed subgroup `H` with Lie algebra 𝔥, and a linear complement 𝔪
of 𝔥 that is stable under the adjoint action of `H`, if σ = π ∘ exp is injective on 𝔪 then it
maps 𝔪 onto `G ⧸ H`. -/
theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type v) [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (exp : GroupLieAlgebra 𝓘(ℝ, E) G → G) (H : Subgroup G)
      (𝔪 : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
      IsLieExp exp → IsClosed (H : Set G) → IsCompl (subgroupLieAlgebra exp H) 𝔪 →
      (∀ h ∈ H, ∀ X ∈ 𝔪, adjoint h X ∈ 𝔪) →
      Set.InjOn (sigmaMap exp H) 𝔪 → Set.SurjOn (sigmaMap exp H) 𝔪 Set.univ := by
  sorry

end OMA.S_mo_309548

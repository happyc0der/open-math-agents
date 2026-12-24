import Mathlib

/-!
# At most one periodic orbit near the singular transcritical Bogdanov-Takens point (tumour model)

Source: the Left to Solve problem tumour-immune-singular-transcritical-bt-unfolding (a community
proposal), built on T. E. F. Lapuz and M. Wechselberger, Escape, Oscillatory Relapse or
Elimination: A Geometric Blow-up Analysis of a Tumour Model with Singular Bifurcations,
arXiv:2609.26327v1 (September 2026): system (2.3) of the PDF (the site calls it Equation (3)),
Section 6.2, Section 6.2.1 (Conjecture: singular transcritical Bogdanov-Takens, with Lemma 6.8)
and Section 7. The model is the dimensionless (E, M, C) part of the tumour-immune model of
Kuznetsov, Makalkin, Taylor and Perelson (Bull. Math. Biol. 1994), as revisited by Osojnik et al.
(J. Theor. Biol. 2020).
Credit: @happyc0der

## The claim (site statement)

For (E, M, C) in [0,∞)^3 (effector cells, tumour cells, effector-tumour conjugates):

  E' = -(M+δ)(E M - ε C) - ε^2 β1 E (M+δ) + ε^3 (α2 C + α1 (M+δ) - γ1 (M+δ) C),
  M' = -(M+δ)(E M - ε C) + ε^2 (M+δ) (β2 M (1-M) - γ2 C),
  C' = (M+δ)(E M - ε C).

Fix positive β2, γ2, δ, α2, γ1 with K := α2/δ - γ1 > 0 and β2 ≠ γ2, and regard (α1, β1, ε) in
(0,∞)^3 (effector supply rate, effector death rate, singular perturbation parameter) as small
unfolding parameters tending to (0, 0, 0). Prove or disprove: for every fixed choice of positive
(β2, γ2, δ, α2, γ1) with K > 0 and β2 ≠ γ2, there exist a neighbourhood U ⊂ [0,∞)^3 of (0,0,0)
in state space and a neighbourhood V ⊂ (0,∞)^3 of (0,0,0) in the parameter space of
(α1, β1, ε) such that, for every (α1, β1, ε) in V, system (3) has at most one non-constant
periodic orbit contained in U ∩ (0,∞)^3. (In particular, no saddle-node of periodic orbits
occurs near the organising centre.)

## Context

The tumour-free subspace {M = C = 0} (the E-axis) is invariant and contains the tumour-free
equilibrium (ε α1/β1, 0, 0), which undergoes a transcritical bifurcation at α1 = β1 β2/γ2. As
(α1, β1, ε) → (0, 0, 0) this singular transcritical bifurcation collides, in state space and
in parameter space, with the nilpotent sBT(B)/sAH(B) complex at the origin. Section 6.2.1 of
the paper conjectures that this collision forms a singular transcritical Bogdanov-Takens (stBT)
organising centre and reserves its complete unfolding (a geometric parameter blow-up in ε, α1
and β1) for future work. Section 7 repeats this and adds that the numerical continuation of the
associated saddle-node of periodic orbits (SNPO) and homoclinic bifurcations will give a more
complete partitioning of the parameter space away from the singular limit. The site presents the
question above as the uniqueness part (absence of saddle-nodes of periodic orbits) of that
unfolding problem; the paper itself does not state it. In the paragraph after its Remark 6.9
the paper argues that the limit cycles of the subcritical AH(B) bifurcation terminate at an SNPO
at some α1 in (α1,sTC - O(ε), α1,sTC), and that the system undergoes a complete canard
explosion in which the small unstable AH cycles grow into the large relaxation oscillations of
its Theorem 5.1; `main` concerns only orbits contained in the fixed neighbourhood U of the
origin.

Direction: `main` asserts the claim as stated (the affirmative answer). A disproof of `main` is
the negative answer: admissible (β2, γ2, δ, α2, γ1) such that for every neighbourhood U of the
origin in [0,∞)^3 and every neighbourhood V of (0,0,0) in (0,∞)^3 some (α1, β1, ε) in V gives
two different non-constant periodic orbits contained in U ∩ (0,∞)^3.

Status: open. The site (December 2026) knows no published proof or counterexample.

## Modelling choices

* A state is X : Fin 3 → ℝ with E = X 0, M = X 1, C = X 2, with the product topology (the sup
  norm); HasDerivAt does not depend on the norm.
* `tumourField β₂ γ₂ δ α₂ γ₁ α₁ β₁ ε` is the site's right-hand side, typed verbatim. Expanded,
  it is system (2.3) of the paper. The time is the paper's desingularised time t; on the
  positive orthant M + δ > 0, so the original time gives the same orbits.
* The fixed parameters are arbitrary reals subject to exactly the site's hypotheses
  (β₂, γ₂, δ, α₂, γ₁ > 0, α₂ / δ - γ₁ > 0, β₂ ≠ γ₂), universally quantified.
* The unfolding parameters form the point ![α₁, β₁, ε] of Fin 3 → ℝ, in this order.
* The orthants are defined coordinatewise: `posOrthant` is (0,∞)^3 and `nonnegOrthant` is
  [0,∞)^3. (In the product order on Fin 3 → ℝ, Set.Ioi 0 would be [0,∞)^3 minus the origin.)
* U is a neighbourhood of the origin relative to [0,∞)^3 (U ∈ 𝓝[nonnegOrthant] 0) with
  U ⊆ [0,∞)^3; no neighbourhood of the origin in ℝ^3 lies inside [0,∞)^3, so this is the only
  possible reading. Likewise the origin is not in (0,∞)^3, so V is a neighbourhood of (0,0,0)
  relative to (0,∞)^3 (V ∈ 𝓝[posOrthant] 0, that is V contains W ∩ (0,∞)^3 for a neighbourhood
  W of the origin in ℝ^3) with V ⊆ (0,∞)^3: the conclusion must hold for all sufficiently small
  positive (α1, β1, ε). Whether the neighbourhoods are open makes no difference, since shrinking
  U or V keeps the conclusion. Thus `main` is equivalent to: there are r, s > 0 such that for all
  α1, β1, ε in (0, s) any two non-constant periodic orbits contained in the cube (0, r)^3 are
  equal.
* A non-constant periodic orbit (`IsNonconstantPeriodicOrbit`) is the range of a solution
  γ : ℝ → ℝ^3 of γ' = F(γ) (HasDerivAt at every real t) that is periodic with some period
  T > 0 and takes two different values; equilibria are excluded. Taking all of ℝ as time domain
  loses nothing, since a periodic solution extends to all times. No minimal period, stability or
  hyperbolicity is asked of the orbit, and it may be any non-constant periodic orbit, not only
  one born in a particular bifurcation.
* At most one: the set of such orbits contained in U ∩ (0,∞)^3 is a subsingleton. Orbits are
  compared as sets, so a periodic solution and its time shifts give one orbit.
* Not formalized: the parenthetical consequence about saddle-nodes of periodic orbits (it is a
  consequence of the claim, not part of it), and the rest of the stBT unfolding (existence region
  and stability of the periodic orbits, homoclinic bifurcations).
-/

namespace OMA.S_tumour_immune_singular_transcritical_bt_unfolding

open Topology

/-- The right-hand side of system (3) of the site (system (2.3) of the paper) at the state
`X = (E, M, C)`, with fixed parameters `β₂ γ₂ δ α₂ γ₁` and unfolding parameters `α₁ β₁ ε`:
`E' = -(M+δ)(E M - ε C) - ε^2 β₁ E (M+δ) + ε^3 (α₂ C + α₁ (M+δ) - γ₁ (M+δ) C)`,
`M' = -(M+δ)(E M - ε C) + ε^2 (M+δ) (β₂ M (1-M) - γ₂ C)`,
`C' = (M+δ)(E M - ε C)`. -/
noncomputable def tumourField (β₂ γ₂ δ α₂ γ₁ α₁ β₁ ε : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let E := X 0
  let M := X 1
  let C := X 2
  ![-(M + δ) * (E * M - ε * C) - ε ^ 2 * β₁ * E * (M + δ)
      + ε ^ 3 * (α₂ * C + α₁ * (M + δ) - γ₁ * (M + δ) * C),
    -(M + δ) * (E * M - ε * C) + ε ^ 2 * (M + δ) * (β₂ * M * (1 - M) - γ₂ * C),
    (M + δ) * (E * M - ε * C)]

/-- The open positive orthant (0,∞)^3, defined coordinatewise. -/
def posOrthant : Set (Fin 3 → ℝ) := {X | ∀ i, 0 < X i}

/-- The closed nonnegative orthant [0,∞)^3, defined coordinatewise. -/
def nonnegOrthant : Set (Fin 3 → ℝ) := {X | ∀ i, 0 ≤ X i}

/-- `O` is a non-constant periodic orbit of the vector field `F` on ℝ^3: the range of a solution
`γ` of `γ' = F(γ)` defined for all real times, periodic with some period `T > 0`, and taking two
different values. -/
def IsNonconstantPeriodicOrbit (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (O : Set (Fin 3 → ℝ)) : Prop :=
  ∃ γ : ℝ → Fin 3 → ℝ, (∀ t, HasDerivAt γ (F (γ t)) t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ (∃ s t, γ s ≠ γ t) ∧ O = Set.range γ

/-- For all admissible fixed parameters there are a neighbourhood `U` of the origin relative to
[0,∞)^3 and a neighbourhood `V` of (0,0,0) relative to (0,∞)^3 such that, for every
(α₁, β₁, ε) in `V`, system (3) has at most one non-constant periodic orbit contained in
`U ∩ (0,∞)^3` (the affirmative answer; a disproof of `main` is the negative answer). -/
theorem main :
    ∀ β₂ γ₂ δ α₂ γ₁ : ℝ, 0 < β₂ → 0 < γ₂ → 0 < δ → 0 < α₂ → 0 < γ₁ →
      0 < α₂ / δ - γ₁ → β₂ ≠ γ₂ →
      ∃ U ∈ 𝓝[nonnegOrthant] (0 : Fin 3 → ℝ), U ⊆ nonnegOrthant ∧
        ∃ V ∈ 𝓝[posOrthant] (0 : Fin 3 → ℝ), V ⊆ posOrthant ∧
          ∀ α₁ β₁ ε : ℝ, ![α₁, β₁, ε] ∈ V →
            {O : Set (Fin 3 → ℝ) |
              IsNonconstantPeriodicOrbit (tumourField β₂ γ₂ δ α₂ γ₁ α₁ β₁ ε) O ∧
                O ⊆ U ∩ posOrthant}.Subsingleton := by
  sorry

end OMA.S_tumour_immune_singular_transcritical_bt_unfolding

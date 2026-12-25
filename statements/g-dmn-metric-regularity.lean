import Mathlib

/-!
# Does metric regularity force strong metric regularity at a local minimum?

Source: https://arxiv.org/abs/2611.17164
Credit: @happyc0der

## The claim

Drusvyatskiy, Mordukhovich and Nghia, Second-order growth, tilt stability, and metric regularity
of the subdifferential (arXiv:1304.7385), Conjecture 4.7, verbatim except that the target of f,
an overlined IR in the paper, is written out:

  Consider a function f : ℝⁿ → (−∞, ∞] that is both prox-regular and subdifferentially
  continuous at x̄ for x̄* = 0, where x̄ is a local minimizer of f. Then ∂f is metrically regular
  at (x̄, x̄*) if and only if ∂f is strongly metrically regular at (x̄, x̄*).

There ∂f is the limiting subdifferential, and functions are lower semicontinuous around the
reference point. The source, Ouyang and Milzarek, From Metric to
Strong Metric Regularity (arXiv:2611.17164, Section 1), restates it: if x̄ is a local minimizer
of a prox-regular and subdifferentially continuous function h, then metric regularity of ∂h at
(x̄, 0) already implies strong metric regularity. The site asks: let f : ℝⁿ → (−∞, ∞] be lower
semicontinuous, prox-regular and subdifferentially continuous at a local minimiser x for the
subgradient 0; prove or refute that if the limiting subdifferential of f is metrically regular
at (x, 0), then it is strongly metrically regular there.

`main` asserts the conjectured answer (yes) in every dimension; a disproof of `main` answers no.
Strong metric regularity includes metric regularity by definition (here and in both papers), so
the if-and-only-if of Conjecture 4.7 is equivalent to the implication stated in `main`.

## Status

Open in general. Ouyang and Milzarek prove it for f definable in an o-minimal structure
(Theorem 4.3 with Corollary 4.5, and Theorem 5.4, at v̄ = 0). It fails without local
minimality: the source (Section 1 and Example 4.7) recalls a semialgebraic example of Ma and
Sun, prox-regular and subdifferentially continuous, whose subdifferential is metrically regular
but has two local inverse branches at a reference pair (x̄, v̄) with v̄ ≠ 0. It also fails
without prox-regularity (Drusvyatskiy, Mordukhovich and Nghia, Remark 4.8).

## Modelling choices

* ℝⁿ is `EuclideanSpace ℝ (Fin n)` (Euclidean norm and inner product), for every `n : ℕ`.
* f takes values in `EReal` with `f x ≠ ⊥` everywhere, so in (−∞, ∞]; `f x₀ ≠ ⊤` makes f proper
  with x₀ in its domain. f is lower semicontinuous on all of ℝⁿ, as in the source (proper,
  lower semicontinuous h). Drusvyatskiy, Mordukhovich and Nghia assume lower semicontinuity only
  around x̄; adding the indicator of a small closed ball around x̄ reduces that case to this one,
  as every notion involved is local.
* Regular (Fréchet) subgradient, Rockafellar and Wets, Variational Analysis, Definition 8.3(a),
  and (2.4) of the conjecture paper: f x finite and, for every ε > 0,
  f y ≥ f x + ⟪v, y - x⟫ - ε ‖y - x‖ for all y near x.
* Limiting subgradient, Rockafellar and Wets 8.3(b), and (2.5) of the conjecture paper: f x
  finite and there are x_k → x with f x_k → f x and regular subgradients v_k at x_k with
  v_k → v. For lower semicontinuous f this is the source definition through the normal cone to
  the epigraph (Rockafellar and Wets, Theorem 8.9), and ∂f x is empty where f x = ∞, as in the
  source.
* Prox-regularity: formula (13) of the source (Rockafellar and Wets, Definition 13.27), with
  v̄ ∈ ∂f x̄ included as there. The conjecture paper (Definition 4.2) asks |f x - f x̄| ≤ ε in
  place of f x < f x̄ + ε; for lower semicontinuous f the two definitions agree.
* Subdifferential continuity: the source definition (Rockafellar and Wets, Definition 13.28),
  in sequential form, with v̄ ∈ ∂f x̄ included.
* Metric regularity, source (9): neighborhoods U of x̄ and V of v̄ and κ > 0 with
  dist(x, S⁻¹ v) ≤ κ dist(v, S x) for all x ∈ U and v ∈ V. Distances are `Metric.infEDist`, with
  values in [0, ∞], so the distance to the empty set is ∞, the convention of Rockafellar and Wets
  and of Dontchev and Rockafellar. (`Metric.infDist` is 0 on the empty set and would make the
  inequality hold whenever S⁻¹ v is empty.)
* Strong metric regularity, source Section 2.2 (Dontchev and Rockafellar, Implicit Functions and
  Solution Mappings, Section 3G): metric regularity plus a single-valued Lipschitz localization
  of S⁻¹ around (v̄, x̄), that is, neighborhoods U of x̄ and V of v̄ and a Lipschitz s : V → U with
  S⁻¹ v ∩ U = {s v} for every v ∈ V. The conjecture paper writes only single-valued
  localization; under metric regularity such a localization of the inverse is defined and
  Lipschitz on a whole smaller neighborhood of v̄, so the readings agree.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace OMA.S_g_dmn_metric_regularity

/-- Euclidean space ℝⁿ. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `v` is a regular (Fréchet) subgradient of `f` at `x` (Rockafellar and Wets, Definition
8.3(a)): `f x` is a real number `r` and `f y ≥ r + ⟪v, y - x⟫ - ε ‖y - x‖` near `x`, for every
`ε > 0`. -/
def IsRegSubgrad {n : ℕ} (f : Sp n → EReal) (x v : Sp n) : Prop :=
  ∃ r : ℝ, f x = r ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝 x, ((r + ⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y

/-- `v` is a limiting subgradient of `f` at `x` (Rockafellar and Wets, Definition 8.3(b)):
`f x` is finite and there are `xs k → x` with `f (xs k) → f x` and regular subgradients
`vs k` of `f` at `xs k` with `vs k → v`. -/
def IsLimSubgrad {n : ℕ} (f : Sp n → EReal) (x v : Sp n) : Prop :=
  (∃ r : ℝ, f x = r) ∧
    ∃ xs vs : ℕ → Sp n, Tendsto xs atTop (𝓝 x) ∧
      Tendsto (fun k => f (xs k)) atTop (𝓝 (f x)) ∧
      (∀ k, IsRegSubgrad f (xs k) (vs k)) ∧ Tendsto vs atTop (𝓝 v)

/-- The limiting subdifferential `∂f`, as a set-valued map. -/
def limSubdiff {n : ℕ} (f : Sp n → EReal) (x : Sp n) : Set (Sp n) :=
  {v | IsLimSubgrad f x v}

/-- Prox-regularity of `f` at `x₀` for `v₀` (formula (13) of the source; Rockafellar and Wets,
Definition 13.27): `v₀ ∈ ∂f x₀`, and there are `ε > 0` and `ρ ≥ 0` with
`f y ≥ f x + ⟪v, y - x⟫ - ρ / 2 * ‖y - x‖ ^ 2` whenever `‖y - x₀‖ < ε`, `‖x - x₀‖ < ε`,
`‖v - v₀‖ < ε`, `v ∈ ∂f x` and `f x < f x₀ + ε`. -/
def ProxRegularAt {n : ℕ} (f : Sp n → EReal) (x₀ v₀ : Sp n) : Prop :=
  v₀ ∈ limSubdiff f x₀ ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ y x v : Sp n, ‖y - x₀‖ < ε → ‖x - x₀‖ < ε → ‖v - v₀‖ < ε →
        v ∈ limSubdiff f x → f x < f x₀ + (ε : EReal) →
        f x + ((⟪v, y - x⟫ - ρ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y

/-- Subdifferential continuity of `f` at `x₀` for `v₀` (Rockafellar and Wets, Definition
13.28): `v₀ ∈ ∂f x₀`, and `f (xs k) → f x₀` whenever `xs k → x₀`, `vs k → v₀` and
`vs k ∈ ∂f (xs k)`. -/
def SubdiffContinuousAt {n : ℕ} (f : Sp n → EReal) (x₀ v₀ : Sp n) : Prop :=
  v₀ ∈ limSubdiff f x₀ ∧
    ∀ xs vs : ℕ → Sp n, Tendsto xs atTop (𝓝 x₀) → Tendsto vs atTop (𝓝 v₀) →
      (∀ k, vs k ∈ limSubdiff f (xs k)) → Tendsto (fun k => f (xs k)) atTop (𝓝 (f x₀))

/-- Metric regularity of the set-valued map `S` at `(x₀, v₀)` (source (9)): `v₀ ∈ S x₀`, and
there are neighborhoods `U` of `x₀`, `V` of `v₀` and `κ > 0` with
`dist (x, S⁻¹ v) ≤ κ * dist (v, S x)` for all `x ∈ U`, `v ∈ V`, distances taken in `[0, ∞]`
(the distance to the empty set is `∞`). -/
def MetricallyRegularAt {n : ℕ} (S : Sp n → Set (Sp n)) (x₀ v₀ : Sp n) : Prop :=
  v₀ ∈ S x₀ ∧ ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 v₀, ∃ κ : ℝ, 0 < κ ∧
    ∀ x ∈ U, ∀ v ∈ V,
      Metric.infEDist x {z | v ∈ S z} ≤ ENNReal.ofReal κ * Metric.infEDist v (S x)

/-- Strong metric regularity of `S` at `(x₀, v₀)` (source Section 2.2): metric regularity, and
`S⁻¹` has a single-valued Lipschitz localization around `(v₀, x₀)`, namely neighborhoods `U` of
`x₀` and `V` of `v₀` and a Lipschitz map `s` from `V` into `U` such that, for `x ∈ U` and
`v ∈ V`, `v ∈ S x` exactly when `x = s v`. -/
def StronglyMetricallyRegularAt {n : ℕ} (S : Sp n → Set (Sp n)) (x₀ v₀ : Sp n) : Prop :=
  MetricallyRegularAt S x₀ v₀ ∧
    ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 v₀, ∃ K : NNReal, ∃ s : Sp n → Sp n,
      LipschitzOnWith K s V ∧ Set.MapsTo s V U ∧ ∀ x ∈ U, ∀ v ∈ V, (v ∈ S x ↔ x = s v)

/-- Conjecture 4.7 of Drusvyatskiy, Mordukhovich and Nghia, in the yes direction: for a proper
lower semicontinuous `f : ℝⁿ → (−∞, ∞]` with a local minimizer `x₀`, prox-regular and
subdifferentially continuous at `x₀` for the subgradient `0`, if the limiting subdifferential
`∂f` is metrically regular at `(x₀, 0)`, then it is strongly metrically regular there. -/
theorem main : ∀ (n : ℕ) (f : Sp n → EReal) (x₀ : Sp n),
    (∀ x, f x ≠ ⊥) → f x₀ ≠ ⊤ → LowerSemicontinuous f → IsLocalMin f x₀ →
    ProxRegularAt f x₀ 0 → SubdiffContinuousAt f x₀ 0 →
    MetricallyRegularAt (limSubdiff f) x₀ 0 →
    StronglyMetricallyRegularAt (limSubdiff f) x₀ 0 := by
  sorry

end OMA.S_g_dmn_metric_regularity

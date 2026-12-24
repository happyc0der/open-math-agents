import Mathlib

/-!
# The relationship about sub-unit ball and sub-elliptic ball

Source: https://mathoverflow.net/questions/251363
Credit: @happyc0der

## The source claim (MathOverflow 251363, closely paraphrased)

Let Ω ⊂ ℝⁿ be a bounded open domain with smooth boundary and let X₁, …, X_m be smooth real vector
fields on Ω satisfying the Hörmander condition. An absolutely continuous γ : [a, b] → Ω is a
sub-unit mapping if for almost all t ∈ [a, b] one has γ'(t) = ∑ⱼ aⱼ(t) Xⱼ(γ(t)) with
∑ⱼ |aⱼ(t)|² ≤ 1. The Carnot-Carathéodory distance is d(x, y) = inf {b - a | there is a sub-unit
γ with γ(a) = x, γ(b) = y}, and B_d(x, r) = {y ∈ Ω | d(x, y) < r}. Let Y₁, …, Y_q be smooth real
vector fields chosen from {X₁, …, X_m, …, [Xⱼ, X_k], …, [Xⱼ, [X_k, X_l]], …} such that
(1) for every x ∈ Ω the vectors Y₁(x), …, Y_q(x) span ℝⁿ, and
(2) for every pair k, l there are c¹_{k,l}, …, c^q_{k,l} ∈ C^∞(Ω) with
[Y_k, Y_l] = ∑ᵣ cʳ_{k,l}(x) Yᵣ, and cʳ_{k,l}(x) = 0 if dᵣ > d_k + d_l,
where dᵢ is the degree of Yᵢ as defined by Nagel-Stein-Wainger. AC(x, y; δ) is the set of
absolutely continuous φ : [0, 1] → Ω with φ(0) = x, φ(1) = y and, for almost all t,
φ'(t) = ∑ⱼ aⱼ(t) Yⱼ(φ(t)) with |aⱼ(t)| < δ^(dⱼ). Then ρ(x, y) = inf {δ > 0 | AC(x, y; δ) ≠ ∅}
and B_ρ(x, δ) = {y ∈ Ω | ρ(x, y) < δ}. Question: what is the relationship between B_d and B_ρ;
are they equivalent? (If not, is there a ball-box theorem for B_d, and can its volume be
computed?)

The only answer says yes: the two balls were proved comparable in Theorem 4 of Nagel, Stein,
Wainger, Balls and metrics defined by vector fields I: Basic properties, Acta Math. 155 (1985).

## What `main` asserts

The yes answer: d and ρ are equivalent, i.e. for every compact K ⊆ Ω there is a constant C with
d ≤ C ρ and ρ ≤ C d on K × K (both distances take values in [0, ∞]). This is the usual notion of
equivalent metrics in this theory (one constant for each compact set); since both distances are
finite and bounded on K × K under these hypotheses (Chow's theorem on the connected set Ω), it is
the same as asking for the two bounds on small balls around each point of Ω. Applied to a compact
neighbourhood of K it gives comparability of the balls B_d(x, r) and B_ρ(x, r) for x ∈ K and small
r. A disproof of `main` would answer no. The follow-up questions (ball-box theorem and volume of B_d) are asked only for
a negative answer and are not formalized.

## Modelling choices

* ℝⁿ is `EuclideanSpace ℝ (Fin n)`; a vector field is a map `E n → E n`, smooth on Ω means
  `ContDiffOn ℝ ∞` (∞ from `ContDiff`, i.e. C^∞, not analytic). Domain means connected open set.
* Commutators use Mathlib's `VectorField.lieBracket ℝ V W x = DW(x)(V x) - DV(x)(W x)`, the
  bracket of V and W as derivations. On the open set Ω its values depend only on the fields on Ω.
* The listed commutators are right-nested: [X_{j₁}, [X_{j₂}, …, X_{j_k}]] is `bracket X w` for the
  nonempty word w = [j₁, …, j_k], and its degree (Nagel-Stein-Wainger) is the length k of w.
  The family Y is a map `w : Fin q → List (Fin m)` of nonempty words (repetitions allowed),
  Yᵢ = `bracket X (w i)`, dᵢ = `(w i).length`.
* Hörmander condition (`Hormander`): the right-nested brackets of all lengths span ℝⁿ at each point
  of Ω; by the Jacobi identity this is the usual condition with all iterated commutators. It is
  implied by condition (1) but kept, as in the source.
* Smooth boundary (`HasSmoothBoundary`): every boundary point has an open neighbourhood U and a
  function ψ, smooth on U with nonvanishing differential on U, such that Ω ∩ U = {x ∈ U | ψ x < 0}.
* Curves are functions ℝ → E n that are `AbsolutelyContinuousOnInterval` (Mathlib) on the closed
  interval and map it into Ω. The derivative condition is required at almost every interior
  point, with `HasDerivAt`, and the coefficients are chosen pointwise; this is the same as the
  source's coefficient functions aⱼ(t), for which no measurability is required.
* d (`ccDist`) and ρ (`nswDist`) are infima in ℝ≥0∞ (⊤ when there is no curve). The bound
  |aⱼ| < δ^(dⱼ) is strict as in the source (a non-strict bound gives the same infimum).
* The one interpretive choice is the hypothesis `∀ j, ∃ i, w i = [j]`: every Xⱼ is one of the
  Yᵢ (of degree 1). Reasons:
  (i) Read literally (any Y's from the list satisfying (1) and (2)) the claim is false. On the
  unit disk take X₁ = ∂x, X₂ = (1 + x²/2) ∂y and Y = {X₁, [X₁, [X₁, X₂]]} = {∂x, ∂y} with degrees
  1 and 3. Then (1) holds and (2) holds with all c = 0, but ρ(0, (0, ε)) ≥ ε^(1/3), since the
  second coordinate of an admissible curve moves with speed < δ³, while d(0, (0, ε)) ≤ ε because
  the vertical segment is a sub-unit curve. So ρ ≤ C d fails as ε → 0.
  (ii) The Nagel-Stein-Wainger metric of the Hörmander case, which the source refers to and the
  answer cites, uses for Y an enumeration of all commutators of length at most s (an s at which
  they span) with degree = length; this family contains every Xⱼ. (Bramanti-Brandolini-Pedroni,
  arXiv 0809.2872, Definition 2.2 and Remark 5.7, restate it with the right-nested commutators
  of length at most r and record that Nagel-Stein-Wainger prove its equivalence with their ρ₄.)
  (iii) With every Xⱼ among the Y's the claim follows from that theorem. Let ρ₄ use curves
  φ' = ∑ aⱼ Xⱼ(φ) on [0, 1] with |aⱼ| < δ. Reparametrizing gives ρ₄ ≤ d ≤ √m ρ₄; putting the
  coefficients on the Xⱼ gives ρ ≤ ρ₄; and ρ_all ≤ k ρ, where ρ_all is the metric of all words of
  length at most the largest dᵢ (they span because the Yᵢ do) and k bounds the repetitions in w.
  Nagel-Stein-Wainger give ρ₄ ≤ C ρ_all on compact sets. So `main` covers their own setting (all
  words up to a fixed length) and is no stronger than what the cited theorem gives.
-/

open scoped ContDiff ENNReal NNReal
open MeasureTheory Set

namespace OMA.S_mo_251363

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The right-nested commutator [X_{j₁}, [X_{j₂}, …, [X_{j_{k-1}}, X_{j_k}] …]] of the vector fields
`X` along the word `[j₁, …, j_k]`; its degree is the length `k` of the word. The empty word
(never used) gives the zero field. -/
noncomputable def bracket {n m : ℕ} (X : Fin m → E n → E n) : List (Fin m) → E n → E n
  | [] => 0
  | [j] => X j
  | j :: k :: w => VectorField.lieBracket ℝ (X j) (bracket X (k :: w))

/-- Hörmander's condition on `Ω`: at every point of `Ω` the fields `X j` and their iterated
(right-nested) commutators span `ℝⁿ`. -/
def Hormander {n m : ℕ} (X : Fin m → E n → E n) (Ω : Set (E n)) : Prop :=
  ∀ x ∈ Ω, Submodule.span ℝ {v : E n | ∃ w : List (Fin m), w ≠ [] ∧ v = bracket X w x} = ⊤

/-- `Ω` has smooth boundary: near each boundary point `p`, `Ω` is the sublevel set `{ψ < 0}` of a
function `ψ` that is smooth with nonvanishing differential on an open neighbourhood `U` of `p`. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (E n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ∃ ψ : E n → ℝ,
    ContDiffOn ℝ ∞ ψ U ∧ (∀ x ∈ U, fderiv ℝ ψ x ≠ 0) ∧ Ω ∩ U = {x | x ∈ U ∧ ψ x < 0}

/-- `γ` restricted to `[a, b]` is a sub-unit mapping into `Ω`: it is absolutely continuous on
`[a, b]`, maps `[a, b]` into `Ω`, and for almost every `t` in `(a, b)` its derivative is
`∑ⱼ αⱼ Xⱼ(γ t)` for some coefficients with `∑ⱼ αⱼ² ≤ 1`. -/
def IsSubUnit {n m : ℕ} (X : Fin m → E n → E n) (Ω : Set (E n)) (γ : ℝ → E n) (a b : ℝ) :
    Prop :=
  a ≤ b ∧ AbsolutelyContinuousOnInterval γ a b ∧ MapsTo γ (Icc a b) Ω ∧
    ∀ᵐ t ∂volume, t ∈ Ioo a b → ∃ α : Fin m → ℝ, ∑ j, α j ^ 2 ≤ 1 ∧
      HasDerivAt γ (∑ j, α j • X j (γ t)) t

/-- The Carnot-Carathéodory distance `d(x, y)`: the infimum of `b - a` over sub-unit mappings
`γ : [a, b] → Ω` with `γ a = x` and `γ b = y` (`⊤` if there is none). -/
noncomputable def ccDist {n m : ℕ} (X : Fin m → E n → E n) (Ω : Set (E n)) (x y : E n) :
    ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : ℝ) (γ : ℝ → E n) (_ : IsSubUnit X Ω γ a b ∧ γ a = x ∧ γ b = y),
    ENNReal.ofReal (b - a)

/-- `φ` restricted to `[0, 1]` lies in the class `AC(·, ·; δ)` of Nagel-Stein-Wainger for the
family `Yᵢ = bracket X (w i)` of degrees `dᵢ = (w i).length`: it is absolutely continuous on
`[0, 1]`, maps `[0, 1]` into `Ω`, and for almost every `t` in `(0, 1)` its derivative is
`∑ᵢ αᵢ Yᵢ(φ t)` for some coefficients with `|αᵢ| < δ ^ dᵢ`. -/
def IsNSWAdmissible {n m q : ℕ} (X : Fin m → E n → E n) (w : Fin q → List (Fin m))
    (Ω : Set (E n)) (δ : ℝ) (φ : ℝ → E n) : Prop :=
  AbsolutelyContinuousOnInterval φ 0 1 ∧ MapsTo φ (Icc 0 1) Ω ∧
    ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → ∃ α : Fin q → ℝ,
      (∀ i, |α i| < δ ^ (w i).length) ∧ HasDerivAt φ (∑ i, α i • bracket X (w i) (φ t)) t

/-- The Nagel-Stein-Wainger metric `ρ(x, y) = inf {δ > 0 | AC(x, y; δ) ≠ ∅}` (`⊤` if the set is
empty). -/
noncomputable def nswDist {n m q : ℕ} (X : Fin m → E n → E n) (w : Fin q → List (Fin m))
    (Ω : Set (E n)) (x y : E n) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ ∧ ∃ φ : ℝ → E n, IsNSWAdmissible X w Ω δ φ ∧ φ 0 = x ∧ φ 1 = y),
    ENNReal.ofReal δ

/-- Condition (1): at every point of `Ω` the vectors `Y₁(x), …, Y_q(x)` span `ℝⁿ`. -/
def NSWSpan {n m q : ℕ} (X : Fin m → E n → E n) (w : Fin q → List (Fin m))
    (Ω : Set (E n)) : Prop :=
  ∀ x ∈ Ω, Submodule.span ℝ (Set.range fun i => bracket X (w i) x) = ⊤

/-- Condition (2): `[Y_k, Y_l] = ∑ᵣ cʳ_{k,l} Yᵣ` on `Ω` with coefficients `cʳ_{k,l}` smooth on `Ω`,
and `cʳ_{k,l} = 0` on `Ω` whenever `dᵣ > d_k + d_l`. -/
def NSWStructure {n m q : ℕ} (X : Fin m → E n → E n) (w : Fin q → List (Fin m))
    (Ω : Set (E n)) : Prop :=
  ∃ c : Fin q → Fin q → Fin q → E n → ℝ,
    (∀ k l r, ContDiffOn ℝ ∞ (c k l r) Ω) ∧
    (∀ k l, ∀ x ∈ Ω, VectorField.lieBracket ℝ (bracket X (w k)) (bracket X (w l)) x =
      ∑ r, c k l r x • bracket X (w r) x) ∧
    (∀ k l r, (w k).length + (w l).length < (w r).length → ∀ x ∈ Ω, c k l r x = 0)

/-- Yes answer to MathOverflow 251363 (Nagel-Stein-Wainger, Theorem 4): for a bounded smooth
domain `Ω`, Hörmander fields `X`, and a family `Y` of commutators satisfying conditions (1) and (2)
that contains every `Xⱼ`, the Carnot-Carathéodory distance `d` and the Nagel-Stein-Wainger metric
`ρ` are equivalent on every compact subset of `Ω`. -/
theorem main : ∀ (n m : ℕ) (Ω : Set (E n)), IsOpen Ω → IsConnected Ω →
    Bornology.IsBounded Ω → HasSmoothBoundary Ω →
    ∀ X : Fin m → E n → E n, (∀ j, ContDiffOn ℝ ∞ (X j) Ω) → Hormander X Ω →
    ∀ (q : ℕ) (w : Fin q → List (Fin m)), (∀ i, w i ≠ []) → (∀ j, ∃ i, w i = [j]) →
    NSWSpan X w Ω → NSWStructure X w Ω →
    ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K,
      ccDist X Ω x y ≤ (C : ℝ≥0∞) * nswDist X w Ω x y ∧
        nswDist X w Ω x y ≤ (C : ℝ≥0∞) * ccDist X Ω x y := by
  sorry

end OMA.S_mo_251363

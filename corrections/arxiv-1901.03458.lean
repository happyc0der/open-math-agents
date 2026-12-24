import Mathlib

/-!
# Monotonicity of entropy for real quadratic rational maps (Conjectures 1.3 and 1.4)

Source: https://arxiv.org/abs/1901.03458, Conjectures 1.3 and 1.4 (Khashayar Filom, Monotonicity
of entropy for real quadratic rational maps). The problem asks to prove or disprove both.

Correction. The previously merged `main` formalized Lemma 2.5 of the paper (a real quadratic
rational map with real critical points has negative Schwarzian derivative), an auxiliary lemma
with a three-line proof, while the problem is the pair of conjectures stated in the abstract and
in Section 1. `main` now states Conjecture 1.3 (the level sets of the real entropy on the unimodal
region of the moduli space are connected) and Conjecture 1.4 (some level set on the
`(+-+)`-bimodal region is disconnected); the Schwarzian helper definitions were dropped.

Modelling notes (paper, Sections 1, 2 and 4).
* The moduli space `M₂(ℝ)` of real quadratic rational maps up to Möbius conjugacy is identified
  with `ℝ²` by Milnor's coordinates `(σ₁, σ₂)`, the first two symmetric functions of the fixed
  point multipliers; connectedness is taken in this plane. The real entropy `h_ℝ(f)` is the
  topological entropy of `f` on `ℝ̂ = ℝ ∪ {∞}` (1.1). It is well defined on `M₂(ℝ) - S(ℝ)`, where
  the symmetry locus `S(ℝ)` is the curve (2.9).
* By Proposition 2.1 every class with real critical points is the class of `z^2 + c` with
  `c > 1/4` or of `(1/μ)(z + 1/z) + a` with `μ ≠ 0`, `a ≥ 0`, and off `S(ℝ)` two real
  representatives of one class are conjugate by a real Möbius map, hence have the same entropy
  and lie in the same region. Level sets are therefore computed from these representatives: the
  second family in the coordinates (4.1)-(4.2), with `t = a μ` and class (4.3), and the first in
  the coordinate `y = (z - c - 1)/(z - c + 1)`. Both normal forms map `ℝ̂` onto `[-1, 1]` with
  critical values `±1`, so `h_ℝ` is the entropy on `[-1, 1] = f(ℝ̂)`, as in (1.3).
* The regions are defined by the position of the two critical points with respect to `f(ℝ̂)`
  (Section 2.4, Figure 3): unimodal means exactly one critical point inside `f(ℝ̂)`, bimodal
  means both, and `(+-+)` means that on `f(ℝ̂)` the map increases, decreases, then increases.
  As in the Caution of Section 2.4 the regions are the closed ones, that is, their closures in
  `M₂(ℝ) - S(ℝ)`, whose boundary points carry a critical point at an end of `f(ℝ̂)`; the closed
  unimodal region is the strip `-6 ≤ σ₁ ≤ 2` off `S(ℝ)`.
* Connected is `IsPreconnected`, so an empty level set counts as connected.

Status. Filom and Pilgrim (arXiv 1910.04705) report a proof of Conjecture 1.4 and Gao
(arXiv 2009.03797) reports a proof of Conjecture 1.3.
-/

namespace OMA.S_arxiv_1901_03458

open Set

/-- The normal form (4.2), `x ↦ 2 μ x (t x + 2) / (μ^2 x^2 + (t x + 2)^2)`, which is
`(1/μ)(z + 1/z) + a` with `t = a μ` conjugated by `z ↦ 2/(μ (z - a))` as in (4.1). For `μ ≠ 0`
it has no real pole and maps `ℝ̂` onto `[-1, 1]` (with `∞ ↦ 2 μ t/(μ^2 + t^2)`); its fixed point
`0` has multiplier `μ`, and its critical points `2/(μ - t)` and `-2/(μ + t)` (read as `∞` when
the denominator vanishes) have critical values `1` and `-1`. -/
noncomputable def normalForm (μ t : ℝ) (x : ℝ) : ℝ :=
  2 * μ * x * (t * x + 2) / (μ ^ 2 * x ^ 2 + (t * x + 2) ^ 2)

/-- The polynomial `z ↦ z^2 + c` in the coordinate `y = (z - c - 1)/(z - c + 1)`, which sends its
critical values `c` and `∞` to `-1` and `1`. With `N = (c + 1) + (1 - c) y` and `D = 1 - y`, so
that `z = N/D`, the map is `y ↦ (N^2 - D^2)/(N^2 + D^2)`. It has no real pole and maps `ℝ̂` onto
`[-1, 1]`; its critical points are `y = 1` (the fixed critical point `∞`) and
`y = (c + 1)/(c - 1)` (the critical point `0`, read as `∞` when `c = 1`). -/
noncomputable def polyNormalForm (c : ℝ) (y : ℝ) : ℝ :=
  (((c + 1) + (1 - c) * y) ^ 2 - (1 - y) ^ 2) / (((c + 1) + (1 - c) * y) ^ 2 + (1 - y) ^ 2)

/-- The point `(σ₁, σ₂)` of `M₂(ℝ) ≅ ℝ²` of the class of `normalForm μ t`, formula (4.3):
`σ₁ = μ - 2 + (4 - t^2)/μ` and `σ₂ = (μ + 1/μ) σ₁ - μ^2 - 2/μ`, which is (2.6) with `a = t/μ`. -/
noncomputable def normalFormClass (μ t : ℝ) : ℝ × ℝ :=
  (μ - 2 + (4 - t ^ 2) / μ, (μ + 1 / μ) * (μ - 2 + (4 - t ^ 2) / μ) - μ ^ 2 - 2 / μ)

/-- The point `(σ₁, σ₂) = (2, 4c)` of the class of `z^2 + c`. -/
def polyClass (c : ℝ) : ℝ × ℝ := (2, 4 * c)

/-- The real symmetry locus `S(ℝ)`: the classes of `k (z + 1/z)` for real `k ≠ 0`, parametrized
as in (2.9). -/
def symmetryLocus : Set (ℝ × ℝ) :=
  {p | ∃ k : ℝ, k ≠ 0 ∧ p = (4 * k - 2 + 1 / k, 4 * k ^ 2 - 4 * k + 5 - 2 / k)}

/-- The real entropy of one of the normal forms above: the topological entropy (Bowen and
Dinaburg, via covers) of the map on the invariant interval `[-1, 1] = f(ℝ̂)`, which is its entropy
on `ℝ̂` by (1.3). -/
noncomputable def realEntropy (f : ℝ → ℝ) : EReal :=
  Dynamics.coverEntropy f (Icc (-1) 1)

/-- The closed unimodal region, for one of the normal forms above (so `f(ℝ̂) = [-1, 1]` with
critical values `±1`): some critical point lies in `[-1, 1]`, and the two critical points do not
both lie in `(-1, 1)`. A critical point at `∞` never lies in `[-1, 1]`, so the real derivative
sees every critical point that matters. -/
def IsUnimodalType (f : ℝ → ℝ) : Prop :=
  (∃ x ∈ Icc (-1 : ℝ) 1, deriv f x = 0) ∧
    ¬ ∃ x ∈ Ioo (-1 : ℝ) 1, ∃ y ∈ Ioo (-1 : ℝ) 1, x ≠ y ∧ deriv f x = 0 ∧ deriv f y = 0

/-- The closed `(+-+)`-bimodal region, for one of the normal forms above: both critical points
lie in `[-1, 1]`, the first being the local maximum (critical value `1`) and the second the local
minimum (critical value `-1`), so that on `[-1, 1]` the map increases, decreases, then
increases. -/
def IsPMPBimodalType (f : ℝ → ℝ) : Prop :=
  ∃ x y : ℝ, -1 ≤ x ∧ x < y ∧ y ≤ 1 ∧ deriv f x = 0 ∧ deriv f y = 0 ∧ f y < f x

/-- The level set `{⟨f⟩ ∈ R : h_ℝ(f) = h}` in `M₂(ℝ) - S(ℝ) ⊆ ℝ²` of the real entropy restricted
to the region `R` given by `IsRegion`, computed from the representatives of Proposition 2.1. -/
def isentrope (IsRegion : (ℝ → ℝ) → Prop) (h : EReal) : Set (ℝ × ℝ) :=
  {p | p ∉ symmetryLocus ∧
    ((∃ μ t : ℝ, μ ≠ 0 ∧ 0 ≤ μ * t ∧ p = normalFormClass μ t ∧ IsRegion (normalForm μ t) ∧
        realEntropy (normalForm μ t) = h) ∨
      (∃ c : ℝ, 1 / 4 < c ∧ p = polyClass c ∧ IsRegion (polyNormalForm c) ∧
        realEntropy (polyNormalForm c) = h))}

/-- Conjectures 1.3 and 1.4: the level sets of `h_ℝ` restricted to the unimodal region of `M₂(ℝ)`
are connected, and some level set of `h_ℝ` restricted to the `(+-+)`-bimodal region is
disconnected. -/
theorem main :
    (∀ h : EReal, IsPreconnected (isentrope IsUnimodalType h)) ∧
      (∃ h : EReal, ¬ IsPreconnected (isentrope IsPMPBimodalType h)) := by
  sorry

end OMA.S_arxiv_1901_03458

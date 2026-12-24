import Mathlib

/-!
# A conjectural inequality for visible points in lattice parallelograms

Source: https://arxiv.org/abs/1909.01306 (Gabriel Khan, Mizan R. Khan, Joydip Saha, Peng Zhao),
abstract, Section 1 and Conjecture 11 (Section 5).

Abstract of the source (excerpt): Let `a, n ∈ ℤ⁺`, with `a < n` and `gcd(a, n) = 1`. Let
`P_{a,n}` denote the lattice parallelogram spanned by `(1, 0)` and `(a, n)`, that is,
`P_{a,n} = {t₁ (1, 0) + t₂ (a, n) : 0 ≤ t₁, t₂ ≤ 1}`, and let
`V(a, n) = # of visible lattice points in the interior of P_{a,n}`.
In this paper we prove some elementary (and straightforward) results for `V(a, n)`. [...]
The numerics and graphs suggest the conjecture that for `a ≠ 1, n - 1`, `V(a, n) / n` satisfies
the inequality `0.5 < V(a, n) / n < 0.75`.

Definitions of the source: a lattice point `(u₁, u₂) ∈ ℤ²` is visible (from the origin) if
`gcd(u₁, u₂) = 1`. The interior of `P_{a,n}` is `{t₁ (1, 0) + t₂ (a, n) : 0 < t₁, t₂ < 1}`.

Formalization notes:
* `main` is Conjecture 11 of the source: for `a ≠ 1, n - 1`, `1/2 < V(a, n) / n < 3/4`, under
  the standing assumptions `1 ≤ a < n` and `gcd(a, n) = 1`. Together with `1 ≤ a < n`, the
  exclusion of `a = 1` and `a = n - 1` is written as `1 < a` and `a + 1 < n`. The ratio
  `V(a, n) / n` is taken in `ℝ` (here `n > 0`).
* `gcd` on `ℤ` is `Int.gcd`, so `(u₁, u₂)` is visible when `Int.gcd u₁ u₂ = 1`.
* The results proved in the source (Theorems 2, 4, 7 and 8, Propositions 3, 5 and 10,
  Corollary 9) and its Conjecture 12 are not asserted here.

Correction: the previously merged `main` stated the second half of Theorem 2 (`V(a, n) = n - 1`
iff `a = 1`, and `V(a, n) = 1` iff `a = n - 1`) and Proposition 3 (`V(a, n) = V(b, n)` for the
inverse `b` of `a` modulo `n`), results the source proves in a few lines, instead of Conjecture 11,
the conjecture stated in the abstract and asked here. `main` now states Conjecture 11;
`interiorPoints` and `V` are unchanged.
-/

namespace OMA.S_arxiv_1909_01306

/-- The lattice points in the interior of `P_{a,n}`: the points `t₁ (1, 0) + t₂ (a, n)` of `ℤ²`
with `0 < t₁ < 1` and `0 < t₂ < 1`. -/
def interiorPoints (a n : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧ 0 < t₂ ∧ t₂ < 1 ∧
    (p.1 : ℝ) = t₁ * 1 + t₂ * a ∧ (p.2 : ℝ) = t₁ * 0 + t₂ * n}

/-- `V(a, n)`: the number of visible lattice points in the interior of `P_{a,n}`. -/
noncomputable def V (a n : ℕ) : ℕ :=
  {p : ℤ × ℤ | p ∈ interiorPoints a n ∧ Int.gcd p.1 p.2 = 1}.ncard

theorem main : ∀ a n : ℕ, 1 < a → a + 1 < n → Nat.Coprime a n →
    (1 / 2 : ℝ) < (V a n : ℝ) / n ∧ (V a n : ℝ) / n < 3 / 4 := by
  sorry

end OMA.S_arxiv_1909_01306

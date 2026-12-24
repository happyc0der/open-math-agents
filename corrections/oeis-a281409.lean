import Mathlib

/-!
# OEIS A281409: Greedy divisibility triples and eventual linearity

Source: https://oeis.org/A281409

At each step take the least unused positive integer such that the
newly completed triple has a term dividing the sum of the other two.
The listed exceptions have seeds 1, 2, 3, 4, 6, and 9.

Correction: ultimately linear now means that from some index on
`a (i + period) = a i + increment` for a fixed positive period, that is, the
first differences are eventually periodic. The earlier version allowed only
period 1 (a constant step), but the source counts seeds 4 and 9 as ultimately
linear although their tails follow A143097, whose steps repeat +2, +2, -1, so
its conclusion was strictly weaker than the conjecture.
-/

namespace OMA.S_oeis_a281409

def DivisibilityTriple (a b c : ℕ) : Prop :=
  a ∣ b + c ∨ b ∣ a + c ∨ c ∣ a + b

def Admissible (a : ℕ → ℕ) (i x : ℕ) : Prop :=
  0 < x ∧ (∀ j < i, a j ≠ x) ∧
    (2 ≤ i → DivisibilityTriple (a (i - 2)) (a (i - 1)) x)

def Greedy (a : ℕ → ℕ) (seed : ℕ) : Prop :=
  a 0 = seed ∧ ∀ i : ℕ, 0 < i → IsLeast {x | Admissible a i x} (a i)

theorem main :
    ∀ seed : ℕ, 0 < seed → seed ∉ ({1, 2, 3, 4, 6, 9} : Finset ℕ) →
      ∃ a : ℕ → ℕ, Greedy a seed ∧
        ¬ ∃ start period increment : ℕ, 0 < period ∧
          ∀ i ≥ start, a (i + period) = a i + increment := by
  sorry

end OMA.S_oeis_a281409


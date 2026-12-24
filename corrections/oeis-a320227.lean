import Mathlib

/-!
# The two largest exceptional starts in the fibers of OEIS A320227

Source: https://oeis.org/A320227
Credit: @saphitv

A trajectory ends at the first 1 and omits that 1. Each unordered pair of
coprime terms is counted once.

Correction: the odd clause now starts at q = 13 instead of 11. The entry
states its odd conjecture under the heading a(n) = 11, 13, 15, ..., but its
own table gives N1(11) = {6}, a single element, so N1(11) has no last two
elements. Read from 11, the odd clause is false, since the fiber of 11 is
{6} without any Collatz assumption, and main was equivalent to the failure
of the Collatz conjecture. The pair claim can only apply from 13 on, the
first odd row with two elements, just as the even claim starts at 12 and
not at 10, where N1(10) = {3}.
-/

namespace OMA.S_oeis_a320227

/-- The finite Collatz trajectory from a positive integer up to, and excluding, 1. -/
inductive Trajectory : ℕ → List ℕ → Prop
  | one : Trajectory 1 []
  | double {n xs} : Trajectory n xs → Trajectory (2 * n) (2 * n :: xs)
  | odd {n xs} : 1 < n → Odd n → Trajectory (3 * n + 1) xs → Trajectory n (n :: xs)

/-- Number of coprime pairs of distinct positions, counting each pair once. -/
def pairCount : List ℕ → ℕ
  | [] => 0
  | n :: xs => xs.countP (fun t => decide (n.Coprime t)) + pairCount xs

def fiber (q : ℕ) : Set ℕ := {n | ∃ xs, Trajectory n xs ∧ pairCount xs = q}

/-- The explicit infinite family singled out in the even rows of the source. -/
def evenFamily (q : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, n = ((4 ^ (q / 2) - 1) / 3) * 2 ^ k}

/-- The largest two elements of s are x and x + gap. -/
def lastGap (s : Set ℕ) (gap : ℕ) : Prop :=
  ∃ x : ℕ, x ∈ s ∧ x + gap ∈ s ∧ ∀ t ∈ s, t ≤ x ∨ t = x + gap

theorem main :
    (∀ n : ℕ, 0 < n → ∃ xs, Trajectory n xs) →
    (∀ q : ℕ, 12 ≤ q → Even q →
      (fiber q \ evenFamily q).Finite ∧ lastGap (fiber q \ evenFamily q) 1) ∧
    (∀ q : ℕ, 13 ≤ q → Odd q →
      (fiber q).Finite ∧ lastGap (fiber q) 2) := by
  sorry

end OMA.S_oeis_a320227

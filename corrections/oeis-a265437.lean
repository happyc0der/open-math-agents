import Mathlib

/-!
# OEIS A265437 conjecture: for members n > 4, A137269(n) > 0 due to primes with only digits 2, 3, 4

Source: https://oeis.org/A265437
Credit: @max-otc

Claim: if n > 4 is in A265437 (n ≥ 1, A265433(n) = 0, 3 ∤ n), then A137269(n) > 0 due to primes with
only digits 2, 3, 4.
Conventions: A265433(n) = 0 is expressed as: no prime p with digit sum n has digit product at least that of every number with digit sum n.
A137269(n) > 0 is expressed as: some prime p with digit sum n has digit product at least that of every prime with digit sum n.
Interpretation: due to primes with only digits 2, 3, 4 is read as: every prime counted by A137269(n) has all
its decimal digits in {2, 3, 4}. These primes all have digit sum n and the same digit product, so one of them
has only the digits 2, 3, 4 exactly when all of them do.

Correction: the merged main concluded only A137269(n) > 0 and left out the clause due to primes with only
digits 2, 3, 4 as explanatory. That clause is the content of the conjecture (it restates the A137269 comment
that in these cases, except n = 4, the maximal primes contain only the digits 2, 3 or 4; for n = 4 they are
13 and 31, which is why n > 4), and without it main only asked for some prime with digit sum n. main now
also requires every prime counted by A137269(n) to have only the digits 2, 3 and 4.
-/

namespace OMA.S_oeis_a265437

/-- Digit sum of m in base 10. -/
def ds (m : ℕ) : ℕ := (Nat.digits 10 m).sum

/-- Digit product of m in base 10. -/
def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod

/-- A265433(n) = 0: no prime with digit sum n attains the maximal digit product over all numbers with digit sum n. -/
def A265433Zero (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ ds p = n ∧ ∀ m : ℕ, ds m = n → dp m ≤ dp p

/-- A137269(n) > 0: some prime with digit sum n attains the maximal digit product among primes with digit sum n. -/
def A137269Pos (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ds p = n ∧ ∀ q : ℕ, q.Prime → ds q = n → dp q ≤ dp p

/-- Every prime counted by A137269(n), that is every prime with digit sum n whose digit product is
maximal among primes with digit sum n, has all its decimal digits in {2, 3, 4}. -/
def A137269Digits234 (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ds p = n → (∀ q : ℕ, q.Prime → ds q = n → dp q ≤ dp p) →
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 4

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → A265433Zero n → 4 < n →
    A137269Pos n ∧ A137269Digits234 n := by
  sorry

end OMA.S_oeis_a265437

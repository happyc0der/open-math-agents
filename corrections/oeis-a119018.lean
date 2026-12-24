import Mathlib

/-!
# A119018: smallest unused number sharing a factor with n and with a(n-1)

Source: https://oeis.org/A119018
Credit: @jarrettbranch

A119018 is `a(1) = 1`; `a(n)` is the smallest number not yet used that is not relatively prime to
`n` nor relatively prime to `a(n-1)`: `1, 2, 6, 4, 10, 8, 14, 12, 3, 15, ...`. The entry records:
*Conjecture: this sequence includes every integer greater than 1.*

Correction: read literally, the rule gives no `a(2)`, since every number is relatively prime to
`a(1) = 1`. The earlier version of this file applied it literally, so its second term was
`sInf ∅ = 0` and it stated the conjecture for the different sequence `1, 0, 3, 6, 10, 2, ...`.
The entry's Maple and Mathematica programs start from `0` (the value of `a(1)` before the 2024
change recorded in the entry), which gives the data value `a(2) = 2`. So for `a(2)` the second gcd
is now taken with `0` instead of `a(1) = 1`; the rule is otherwise unchanged, and the terms match
the data.

Conventions:
* *Number* means positive integer, as in the data. (`0` is not relatively prime to anything
  except `1`, but it never occurs.)
* `terms n` is the list `[a(1), ..., a(n+1)]`. The next term `a(n+2)` is the least positive `m`
  not in the list with `gcd(m, n+2) ≠ 1` and `gcd(m, a(n+1)) ≠ 1`, except that for `a(2)`
  (`n = 0`) the second gcd is taken with `0` in place of `a(1)`. Such an `m` always exists
  (`m = 2` for `a(2)`; otherwise large multiples of `(n+2) * a(n+1)`, as `a(n+1) ≥ 2` once
  `n ≥ 1`), so `sInf` is the actual minimum.
-/

namespace OMA.S_oeis_a119018

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ m ∉ L ∧ Nat.gcd m (n + 2) ≠ 1 ∧
      Nat.gcd m (if n = 0 then 0 else L.getLast?.getD 1) ≠ 1}]

/-- OEIS A119018 conjecture: every integer greater than 1 occurs in the sequence. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, m ∈ terms n := by
  sorry

end OMA.S_oeis_a119018

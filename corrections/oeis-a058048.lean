import Mathlib

/-!
# OEIS A058048: generalized Collatz orbits avoiding 1

Source: https://oeis.org/A058048
Credit: @JensFred

Use the one-factor recurrence in the OEIS definition. At each iterate,
divide by the least prime factor if it is at most p, and otherwise apply
the multiplication step. The linked Murad discussion batches divisions
by distinct small prime factors in its displayed orbits.

A prime p belongs to A058048 when some start n > 1 has all its iterates
above 1. The entry lists the members up to 401 and says that the missing
primes are as yet only conjectures: each prime up to 401 missing from its
data is conjectured not to belong, that is, every start n > 1 reaches 1.
The 2012 update of the linked Prime Puzzle 114 gives starts for the
missing primes 89, 317 and 349 whose orbits enter cycles avoiding 1
(checked for this map), so main states the conjecture for the other
twenty missing primes.
https://www.primepuzzles.net/puzzles/puzz_114.htm

Correction: the merged main said that every prime p > 3 belongs to
A058048, following a passing remark on the Prime Puzzle page. That
contradicts the conjecture of the entry, which keeps 5, 7, 29, 41, 79 and
the other missing primes out of the sequence, so main now says that for
each of the twenty primes listed in main every start n > 1 reaches 1.
-/

namespace OMA.S_oeis_a058048

def generalizedCollatzStep (p x : ℕ) : ℕ :=
  if p < Nat.minFac x then x * p + 1 else x / Nat.minFac x

theorem main :
    ∀ p ∈ ({3, 5, 7, 29, 41, 79, 107, 109, 127, 149, 157, 179, 191, 199, 211, 307, 311, 337, 359,
        397} : Finset ℕ),
      ∀ n : ℕ, 1 < n → ∃ k : ℕ, (generalizedCollatzStep p)^[k] n = 1 := by
  sorry

end OMA.S_oeis_a058048

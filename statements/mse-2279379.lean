import Mathlib

/-!
# What is the latest verified research on the 3x+1 Problem?

Source: https://math.stackexchange.com/questions/2279379/what-is-the-latest-verified-research-on-the-3x1-problem
Credit: @happyc0der

The Mathematics Stack Exchange post (Yuval Levental, May 2017) is a request for the latest
verified research on the 3x+1 problem. As the Left to Solve page summarises it, the post quotes
Wikipedia on the known cycle results (listed below) and asks what verified progress has been
made beyond them, on cycles or anything else. The page states the open problem the post is about
as the Collatz conjecture, with explicit criteria:

  Collatz (3x+1) conjecture: prove or disprove that, starting from any positive integer n,
  repeated application of T(n) = n/2 for n even, T(n) = 3n+1 for n odd, eventually reaches 1.
  What counts as a solution: a proof for all n >= 1; or a starting value with a proof that it
  never reaches 1, for example a cycle that does not contain 1.

`main` states this proposition in the direction the conjecture asserts: every positive integer
reaches 1. A proof of `main` is the first kind of solution. The negation of `main` says exactly
that some positive starting value never reaches 1 (whether its orbit runs into a cycle avoiding
1 or is unbounded), which is the second kind; so a disproof of `main` answers no.

Known results listed on the page (from the source, quoting Wikipedia), where a k-cycle is a cycle
made of k increasing runs, each followed by a decreasing run:
* Steiner (1977): the only 1-cycle is the trivial one, (1; 2).
* Simons (2004): there is no 2-cycle (by Steiner's method).
* Simons and de Weger (2003): there is no k-cycle for k <= 68.
* Beyond 68 the method gives upper bounds for elements of a cycle: if there is a 75-cycle, at
  least one of its elements is less than 2385 * 2^50.
Later work not quoted on the page includes Hercher (J. Integer Sequences, 2023: there is no
m-cycle with m <= 91) and Tao (Forum Math. Pi, 2022: almost all orbits attain almost bounded
values). None of this settles the conjecture, which is open.

Conventions used in this translation:
* `collatzStep` is the map T on the natural numbers: `n / 2` when `n % 2 = 0` (exact division,
  since n is even), `3 * n + 1` otherwise. It agrees with `CollatzConjecture.collatzStep` of
  formal-conjectures (which tests `Even n`), and `main` has the same content as
  `CollatzConjecture.collatz_conjecture` there.
* Reaching 1 means `collatzStep^[k] n = 1` for some number of steps `k`; `k = 0` is allowed, so
  n = 1 qualifies at once (it also returns to 1 after three steps, through 4 and 2).
* Starting values range over the positive integers, as on the page. The value 0 is excluded:
  T(0) = 0, so the orbit of 0 never reaches 1.
-/

namespace OMA.S_mse_2279379

/-- One step of the Collatz map `T`: `n / 2` for even `n`, `3 * n + 1` for odd `n`. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz conjecture, as the Left to Solve page states the problem: every positive integer
reaches `1` after finitely many applications of `collatzStep`. A disproof is a positive starting
value whose orbit never reaches `1`. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatzStep^[k] n = 1 := by
  sorry

end OMA.S_mse_2279379

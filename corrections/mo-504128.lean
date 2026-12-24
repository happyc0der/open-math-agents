import Mathlib

/-!
# Burgess with an integer variable whose prime divisors are restricted?

Source: https://mathoverflow.net/questions/504128
Credit: @fengerzh

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_504128

open scoped BigOperators Topology
open Filter

/-- The positive integers up to the cutoff whose prime divisors have
residues in the allowed set. The integer 1 is included. -/
def greenIntegers (m : ℕ) (residues : Finset ℕ) (cutoff : ℕ) : Finset ℕ :=
  (Finset.Icc 1 cutoff).filter fun n =>
    ∀ p ∈ n.primeFactors, p % m ∈ residues

/-- The average of the Jacobi symbol (n/q) over the green integers n ≤ N. -/
noncomputable def meanJacobi (m : ℕ) (residues : Finset ℕ) (N q : ℕ) : ℝ :=
  let green := greenIntegers m residues N
  (∑ n ∈ green, (jacobiSym (n : ℤ) q : ℝ)) / (green.card : ℝ)

/-- Corrected statement. The source writes the cutoff as n ≤ q, a typo for n ≤ N: it sets
N ∼ q^{1/2} and never uses N otherwise, offers a smaller exponent in (1/4, 1/2) as a harder
variant (meaningful only if N is the length of the sum), and says that without the colour
restriction this is just the Burgess bound, which is about short sums (with cutoff q the
uncoloured sum is a complete character sum, equal to 0). So the average of (n/q) over green
n ≤ N (residues 1 and 5 modulo 7, the source’s example) is now taken for every cutoff N = N(q)
asymptotically equivalent to √q, as q → ∞ along odd square-free q (odd, as the Jacobi symbol
needs); the optional harder exponents are not included. -/
theorem main :
    ∀ N : ℕ → ℕ,
      Asymptotics.IsEquivalent atTop (fun q : ℕ => (N q : ℝ)) (fun q : ℕ => Real.sqrt (q : ℝ)) →
      Tendsto (fun q : ℕ => meanJacobi 7 {1, 5} (N q) q)
        (atTop ⊓ principal {q : ℕ | Odd q ∧ Squarefree q}) (𝓝 0) := by
  sorry

end OMA.S_mo_504128

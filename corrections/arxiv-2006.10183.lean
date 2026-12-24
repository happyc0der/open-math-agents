import Mathlib

/-!
# Limit of normalized maximal Young graph dimensions

Vasilii Duzhin and Nikolay Vasilyev, *Asymptotic behaviour of normalized
dimensions of standard and strict Young diagrams – growth and oscillations*,
§§1.1–1.2, 5.2 and 5.3. The limit is now known to exist by Aggarwal and
Elboim (arXiv:2605.25995, Theorem 1).

Corrected: main used to also assert the analogous limit for strict diagrams
(the Schur graph, normalized by equation (2)). The problem asks only the
Vershik–Kerov question about the maximal dimension of an irreducible linear
representation of S_n, so that extra conjunct made main strictly stronger
than the problem, and a disproof of the strict limit alone would have counted
as a disproof. The strict conjunct and strictMax, used only by it, are
removed; IsShape, hook and ordinaryMax are unchanged.

Source: https://arxiv.org/pdf/2006.10183#page=3
-/

namespace OMA.S_arxiv_2006_10183

open Filter
open scoped Topology

/-- A partition of n is represented by column heights in decreasing order,
with zero columns appended to length n. -/
def IsShape {n : ℕ} (h : Fin n → Fin (n + 1)) : Prop :=
  Antitone h ∧ ∑ i, (h i : ℕ) = n

/-- The hook length of box j in column i counts this box, the boxes above it
in its column, and the boxes in the same row in the columns to its right. -/
def hook {n : ℕ} (h : Fin n → Fin (n + 1)) (i : Fin n) (j : ℕ) : ℕ :=
  (h i : ℕ) - j + (Finset.univ.filter (fun k : Fin n => i < k ∧ j < (h k : ℕ))).card

/-- The maximum ordinary diagram dimension at level n of the Young graph,
using the hook-length formula. -/
noncomputable def ordinaryMax (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ h : Fin n → Fin (n + 1), IsShape h ∧
    d = (n.factorial : ℝ) /
      (∏ i : Fin n, ∏ j ∈ Finset.range (h i : ℕ), (hook h i j : ℝ))}

/-- The levelwise maximum d(n) = ordinaryMax n of the Young graph has a finite
normalized limit: -(1/√n) ln(d(n)/√(n!)) converges as n → ∞, with the
normalization of §5.2. -/
theorem main :
    ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (Real.log (n.factorial : ℝ) / 2 - Real.log (ordinaryMax n)) / Real.sqrt n)
      atTop (𝓝 c) := by
  sorry

end OMA.S_arxiv_2006_10183

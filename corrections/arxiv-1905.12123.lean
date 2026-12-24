import Mathlib

/-!
# The Alternative Hypothesis on the spacing of zeta zeros is false

Jeffrey C. Lagarias and Brad Rodgers, *Higher Correlations and the Alternative Hypothesis*,
Section 2.1 and Conjecture 2.2. https://arxiv.org/abs/1905.12123

Label the nontrivial zeros of the Riemann zeta function σ_j + iγ_j with γ_j ≤ γ_{j+1}, and
normalize them as γ̃_j = γ_j log|γ_j| / (2π), so that they have average density 1.
Conjecture 2.2 (the Alternative Hypothesis): for all sufficiently large j,
γ̃_{j+1} − γ̃_j = h_j + o(1), with h_j an element of {1/2, 1, 3/2, 2, ...} for all j.
The paper says this is almost certainly false (the GUE Hypothesis contradicts it), but no one
has been able to disprove it, and its Theorem 3.1 shows that what is currently known about the
correlations of the zeros (Theorem 2.4) cannot rule it out. `main` states that the Alternative
Hypothesis is false.

Conventions. Zeros are counted with multiplicity: this is the convention under which the zero
count (1) of the paper is von Mangoldt's theorem, and a multiple zero gives gaps 0. Only the
tail j → ∞ matters, so the nontrivial zeros with positive ordinate are listed by increasing
ordinate: `ordinate n` is the n-th of them for n ≥ 1, and `ordinate 0 = 0` is a junk value that
enters only the j = 0 term, so it cannot affect the limit. For each T only finitely many zeros
have 0 < Im s ≤ T (`IsCompact.inter_riemannZetaZeros_finite`) and each has a finite positive
analytic order, so `zeroCount` is a genuine count. As in the paper, the Riemann Hypothesis is not
assumed.

Correction. The previously merged `main` was Proposition 4.4 of the paper (the a-discrete sine
process is simple), a lemma proved there in a few lines that says nothing about zeta zeros. The
problem asks whether the known correlation results can rule out the Alternative Hypothesis; the
source itself answers no (Theorem 3.1), and the open problem it leaves, named in the problem
notes, is to rule the Alternative Hypothesis out. `main` now states that: the negation of
Conjecture 2.2.
-/

namespace OMA.S_arxiv_1905_12123

open Filter
open scoped Topology

/-- The number of nontrivial zeros ρ of ζ with 0 < Im ρ ≤ T, counted with multiplicity. -/
noncomputable def zeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {s ∈ riemannZetaZeros | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T},
    analyticOrderNatAt riemannZeta ρ

/-- γ_n for n ≥ 1: the n-th positive ordinate of the nontrivial zeros of ζ, listed by
increasing ordinate and counted with multiplicity (ties give repeated values). -/
noncomputable def ordinate (n : ℕ) : ℝ :=
  sInf {T : ℝ | n ≤ zeroCount T}

/-- The normalized zero γ̃_n = γ_n log|γ_n| / (2π). -/
noncomputable def normalizedOrdinate (n : ℕ) : ℝ :=
  ordinate n * Real.log (ordinate n) / (2 * Real.pi)

/-- The admissible gaps {1/2, 1, 3/2, 2, ...} of the Alternative Hypothesis. -/
def halfIntegerGaps : Set ℝ :=
  {x | ∃ k : ℕ, 1 ≤ k ∧ x = k / 2}

/-- Conjecture 2.2 (the Alternative Hypothesis): γ̃_{j+1} − γ̃_j = h_j + o(1) as j → ∞, for
some sequence h_j with values in {1/2, 1, 3/2, 2, ...}. -/
def AlternativeHypothesis : Prop :=
  ∃ h : ℕ → ℝ, (∀ j, h j ∈ halfIntegerGaps) ∧
    Tendsto (fun j => normalizedOrdinate (j + 1) - normalizedOrdinate j - h j) atTop (𝓝 0)

/-- The Alternative Hypothesis is false. -/
theorem main : ¬ AlternativeHypothesis := by
  sorry

end OMA.S_arxiv_1905_12123

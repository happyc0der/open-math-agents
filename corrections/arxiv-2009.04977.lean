import Mathlib

/-!
# Total variation mixing of the hit-and-run version of top-to-random

Source: https://arxiv.org/abs/2009.04977 (Samuel Boardman, Daniel Rudolf and Laurent
Saloff-Coste, The hit-and-run version of top-to-random), the abstract and the list of facts, open
questions and conjecture in Example 1.2.

Top-to-random on the symmetric group S_n is the random walk driven by
mu = (1/n) * (delta_{sigma_1} + ... + delta_{sigma_n}), where sigma_i = (i, i-1, ..., 2, 1) takes
the top card and inserts it at position i. Its hit-and-run version is driven by
q = (1/n) * sum_{i = 1}^{n} (1/i) * sum_{k = 0}^{i-1} delta_{sigma_i^k}: pick i uniformly in
{1, ..., n}, then k uniformly in {0, ..., i - 1}, and insert the top card at position i k times in
a row (i is the order of sigma_i). The paper shows that in L^2 and sup-norm hit-and-run accelerates
mixing at most by a constant factor (independent of n); in total variation it only records that
the mixing time of q is at least of order n and at most of order n log n, and it leaves open whether
hit-and-run mixes faster than top-to-random by more than a constant factor, asking for the order
of the total variation mixing time and conjecturing that it is n log n, as for top-to-random.

`main` states that the total variation speed-up is bounded by a constant independent of n: there
is C with t_mix(top-to-random, n) at most C times t_mix(hit-and-run, n) for every n at least 2.
A proof answers the question with no (the paper's conjectured direction; since top-to-random
mixes in total variation at time n log n, this makes the total variation mixing time of q of
order n log n); a disproof answers yes.

Modelling notes. Positions are 0-indexed by `Fin n`, a permutation sends the position of each card
to its new position, and `insertTop j` is the paper's sigma_{j+1}: it sends 0 to j and p to p - 1
for 1 <= p <= j. Its order is j + 1, so the inner sum of `hitAndRun` runs over k = 0, ..., j. The
walk driven by a measure mu has kernel M(x, y) = mu(x^{-1} y) and starts at the identity, as in
the paper. The total variation distance to the uniform measure at time t is
(1/2) * sum_g |M^t(1, g) - 1/n!|, and the mixing time is the least t at which it is at most 1/4.
Both walks converge to the uniform measure, so this set of times is nonempty. Any fixed
threshold in (0, 1/2) gives mixing times within constant factors of each other, and multiplying
on the left instead of the right or reading the cycle notation the other way round leaves the
distance unchanged, so none of these conventions affects the answer. For n at least 2 both
mixing times are at least 1, so finitely many n can always be absorbed into C.

Correction. The previously merged statement formalized only Lemma 2.1 of the paper, the
eigenvalues and eigenvectors of the chain that follows a single card, which the paper proves by
direct computation. It contained no walk on S_n, no total variation distance and no mixing time,
so it did not state the open question. This version replaces the single-card matrix K, its
eigenvectors and the helper `tail` by the two walks on S_n, their total variation distance to
uniform and their mixing times, and states the question.
-/

namespace OMA.S_arxiv_2009_04977

open Equiv

/-- The paper's sigma_{j+1} = (j+1, j, ..., 2, 1), with 0-indexed positions: take the top card
(position 0) and insert it at position j, so the cards at positions 1, ..., j move up by one.
It is the inverse of the Mathlib cycle `Fin.cycleRange j` = (0 1 ... j). -/
def insertTop {n : ℕ} (j : Fin n) : Perm (Fin n) := (Fin.cycleRange j)⁻¹

/-- The top-to-random measure on S_n: each `insertTop j`, for j in `Fin n`, gets mass 1/n. -/
noncomputable def topToRandom (n : ℕ) (g : Perm (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, if insertTop j = g then (1 : ℝ) else 0

/-- The hit-and-run measure q: pick j uniformly in `Fin n`, then k uniformly in {0, ..., j}
(j + 1 is the order of `insertTop j`), and apply `insertTop j` k times. -/
noncomputable def hitAndRun (n : ℕ) (g : Perm (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) *
    ∑ k ∈ Finset.range ((j : ℕ) + 1), if insertTop j ^ k = g then (1 : ℝ) else 0

/-- The transition matrix M(x, y) = mu(x^{-1} y) of the random walk on S_n driven by mu. -/
noncomputable def walk {n : ℕ} (μ : Perm (Fin n) → ℝ) : Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ :=
  fun x y => μ (x⁻¹ * y)

/-- The total variation distance between the law at time t of the walk driven by mu, started at
the identity, and the uniform measure on S_n. -/
noncomputable def tvDist {n : ℕ} (μ : Perm (Fin n) → ℝ) (t : ℕ) : ℝ :=
  (1 / 2) * ∑ g : Perm (Fin n), |(walk μ ^ t) 1 g - 1 / (n.factorial : ℝ)|

/-- The total variation mixing time: the least t at which the distance is at most 1/4. -/
noncomputable def tmix {n : ℕ} (μ : Perm (Fin n) → ℝ) : ℕ :=
  sInf {t : ℕ | tvDist μ t ≤ 1 / 4}

/-- The total variation speed-up of hit-and-run over top-to-random is bounded by a constant
independent of n. -/
theorem main : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    (tmix (topToRandom n) : ℝ) ≤ C * (tmix (hitAndRun n) : ℝ) := by
  sorry

end OMA.S_arxiv_2009_04977

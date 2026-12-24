import Mathlib

namespace OMA.S_arxiv_2001_06995

def translate {v : ℕ} (a : ZMod v) (B : Finset (ZMod v)) : Finset (ZMod v) :=
  B.map (Equiv.addRight a).toEmbedding

/-- `base` lists base blocks of a cyclic `(v, k, lam)`-design on the points `ZMod v`, one block
from each block orbit. The blocks of the design are the distinct translates of each base block,
the orbit of `base i` being taken once for each index `i`, so an orbit listed twice gives
repeated blocks, which a design with `lam ≥ 2` may have. Every base block has `k` points and
every pair of distinct points lies in exactly `lam` blocks, counted with multiplicity. Every
cyclic design on `ZMod v` arises in this way, by choosing one block from each of its orbits. -/
def IsCyclicDesign {v n : ℕ} (k lam : ℕ) (base : Fin n → Finset (ZMod v)) : Prop :=
  (∀ i, (base i).card = k) ∧
  ∀ x y : ZMod v, x ≠ y →
    ∑ i, {B : Finset (ZMod v) | (∃ a, translate a (base i) = B) ∧ x ∈ B ∧ y ∈ B}.ncard = lam

/-- One block can be chosen from each block orbit, a translate of each base block, so that the
chosen blocks are pairwise disjoint. -/
def HasDisjointOrbitRepresentatives {v n : ℕ} (base : Fin n → Finset (ZMod v)) : Prop :=
  ∃ shift : Fin n → ZMod v, ∀ i j, i ≠ j →
    Disjoint (translate (shift i) (base i)) (translate (shift j) (base j))

/-- Conjecture 3 of the paper, as the site states it: for every `k ≥ 3` there is `v₀` such that
for all `v ≥ v₀` and all `1 ≤ lam ≤ k - 1`, in every cyclic `(v, k, lam)`-design one can choose
one block from each block orbit so that the chosen blocks are pairwise disjoint.

Correction: the earlier main was the paper's Conjecture 4 (Novák's symmetric form for cyclic
STS(v), v ≡ 1 mod 6), not the site question: it fixed k = 3 and lam = 1, had no threshold v₀,
left out v ≡ 3 mod 6 and added the symmetry conditions (no chosen block contains 0, never both x
and -x), so neither statement implied the other. main now ranges over all k ≥ 3, all large v and
1 ≤ lam ≤ k - 1, with designs given by base blocks so that repeated blocks are allowed, as in the
superimposed copies of a cyclic symmetric design that the paper uses to show a threshold is
needed. -/
theorem main :
    ∀ k : ℕ, 3 ≤ k → ∃ v₀ : ℕ, ∀ v : ℕ, v₀ ≤ v → ∀ lam : ℕ, 1 ≤ lam → lam ≤ k - 1 →
      ∀ (n : ℕ) (base : Fin n → Finset (ZMod v)), IsCyclicDesign k lam base →
        HasDisjointOrbitRepresentatives base := by
  sorry

end OMA.S_arxiv_2001_06995

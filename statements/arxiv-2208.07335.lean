import Mathlib

/-!
# Properties of 8-contraction-critical graphs with no K_7 minor

Source: https://arxiv.org/abs/2208.07335
Credit: @max-otc

Claim: every graph with no K_7 minor is 7-colorable. The abstract calls the paper one step in
the effort to prove this, which it says remains open (August 2022).
Status: Dvorak, Norin and Turcotte, arXiv:2612.22338 (14 December 2026, not yet refereed),
Theorem 1.1, announce a proof of exactly this claim, for finite simple graphs with minors
given by branch-set models as here.
Here G is 8-contraction-critical if it is not 7-colorable but every proper minor is 7-colorable,
so a minor-minimal counterexample would be an 8-contraction-critical graph with no K_7 minor.
Known (proved in the paper, Theorem 2.5, the first half of Theorem 1.2(ii)): every
8-contraction-critical graph with no K_7 minor has at most one vertex of degree 8.
Conventions: graphs are finite simple graphs. A minor is defined through branch sets
(pairwise disjoint, nonempty, connected, with an edge between the branch sets of adjacent vertices).
A proper minor is a minor that is not isomorphic to G.
Not stated here: Hadwiger's conjecture for K_7 (6-colorability), which is stronger.

Correction: main used to state the known result above instead of the claim that the source
abstract and this problem pose. The known result is weaker: the claim implies it vacuously, since
by the claim no 8-contraction-critical graph lacks a K_7 minor, so a proof of the old main would
not settle the problem. main now states the claim. IsMinor and IsCritical8 are unchanged;
IsCritical8 is no longer used by main and is kept for the definition above.
-/

namespace OMA.S_arxiv_2208_07335

/-- `H` is a minor of `G`, witnessed by branch sets. -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → Set V,
    (∀ w, (f w).Nonempty) ∧
    (∀ w, (G.induce (f w)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (f u) (f v)) ∧
    (∀ u v, H.Adj u v → ∃ a ∈ f u, ∃ b ∈ f v, G.Adj a b)

/-- `G` is 8-contraction-critical: not 7-colorable, every proper minor is 7-colorable. -/
def IsCritical8 {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ G.Colorable 7 ∧
    ∀ (W : Type) (H : SimpleGraph W), IsMinor H G → ¬ Nonempty (H ≃g G) → H.Colorable 7

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G → G.Colorable 7 := by
  sorry

end OMA.S_arxiv_2208_07335

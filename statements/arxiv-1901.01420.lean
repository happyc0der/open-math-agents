import Mathlib

/-!
# Is every Choquet topological group strong Choquet?

Taras Banakh and Olena Hryniv, *Some Baire category properties of topological
groups*, Problem 2. https://arxiv.org/abs/1901.01420

Problem 2 of the paper asks whether each Choquet topological group is strong Choquet.
main states the affirmative answer; a disproof is a topological group that is Choquet
but not strong Choquet. The two games below are the paper's Choquet game and strong
Choquet game, with player I for the paper's player E and player II for its player N.

Correction: the earlier version of this file stated Theorem 1, (1) iff (2), of the same
paper (a Hausdorff Baire topological group is metrizable exactly when it is
point-cosmic), which the paper proves in a few lines and which is not the open question
asked by the problem page and the abstract. This version replaces pointNetwork by
definitions of Choquet and strong Choquet spaces through their games, drops the T2 and
Baire hypotheses, which Problem 2 does not have, and states Problem 2.
-/

namespace OMA.S_arxiv_1901_01420

open Set Filter Topology

/-- X is a Choquet space: player II has a winning strategy in the Choquet game on X.
Player I opens with a nonempty open set U 0; in round n player II answers with a
nonempty open set V n contained in U n, and player I goes on with a nonempty open set
U (n + 1) contained in V n. Player II wins the run when the intersection of all V n is
nonempty. A strategy σ of II maps the moves U 0, ..., U n of I made so far to the
answer V n. It must answer legally at every position that legal moves of I reach, and
it is winning when II wins every infinite run in which I moves legally. -/
def ChoquetSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ σ : (n : ℕ) → (Fin (n + 1) → Set X) → Set X,
    (∀ (U : ℕ → Set X) (n : ℕ),
      (∀ k ≤ n, IsOpen (U k) ∧ (U k).Nonempty) →
      (∀ k < n, U (k + 1) ⊆ σ k (fun i => U i)) →
      IsOpen (σ n (fun i => U i)) ∧ (σ n (fun i => U i)).Nonempty ∧
        σ n (fun i => U i) ⊆ U n) ∧
    (∀ U : ℕ → Set X,
      (∀ k, IsOpen (U k) ∧ (U k).Nonempty) →
      (∀ k, U (k + 1) ⊆ σ k (fun i => U i)) →
      (⋂ n, σ n (fun i => U i)).Nonempty)

/-- X is a strong Choquet space: player II has a winning strategy in the strong Choquet
game on X. In round n player I plays an open set U n and a point x n of U n, where U n
must be contained in the previous answer V (n - 1) of II when n is at least 1; player II
answers with an open set V n such that x n lies in V n and V n is contained in U n.
Player II wins the run when the intersection of all V n is nonempty. Strategies are as
in ChoquetSpace, now reading the moves (U 0, x 0), ..., (U n, x n) of I. -/
def StrongChoquetSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ σ : (n : ℕ) → (Fin (n + 1) → Set X) → (Fin (n + 1) → X) → Set X,
    (∀ (U : ℕ → Set X) (x : ℕ → X) (n : ℕ),
      (∀ k ≤ n, IsOpen (U k) ∧ x k ∈ U k) →
      (∀ k < n, U (k + 1) ⊆ σ k (fun i => U i) (fun i => x i)) →
      IsOpen (σ n (fun i => U i) (fun i => x i)) ∧ x n ∈ σ n (fun i => U i) (fun i => x i) ∧
        σ n (fun i => U i) (fun i => x i) ⊆ U n) ∧
    (∀ (U : ℕ → Set X) (x : ℕ → X),
      (∀ k, IsOpen (U k) ∧ x k ∈ U k) →
      (∀ k, U (k + 1) ⊆ σ k (fun i => U i) (fun i => x i)) →
      (⋂ n, σ n (fun i => U i) (fun i => x i)).Nonempty)

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    ChoquetSpace G → StrongChoquetSpace G := by
  sorry

end OMA.S_arxiv_1901_01420

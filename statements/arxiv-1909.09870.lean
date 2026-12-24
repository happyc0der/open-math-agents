import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1909_09870

def adjacent {v e : ℕ} (source target : Fin e → Fin v) (deleted : Option (Fin e))
    (x y : Fin v) : Prop :=
  ∃ i : Fin e, some i ≠ deleted ∧
    ((source i = x ∧ target i = y) ∨ (source i = y ∧ target i = x))

def incident {v e : ℕ} (source target : Fin e → Fin v) (x : Fin v) (i : Fin e) : Prop :=
  source i = x ∨ target i = x

def threeEdgeColourable {v e : ℕ} (source target : Fin e → Fin v) : Prop :=
  ∃ c : Fin e → Fin 3, ∀ (x : Fin v) (i j : Fin e), i ≠ j →
    incident source target x i → incident source target x j → c i ≠ c j

def hasCircularFlow {v e : ℕ} (source target : Fin e → Fin v) (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ f : Fin e → ℝ,
    (∀ i, 1 ≤ |f i| ∧ |f i| ≤ r - 1) ∧
    ∀ x : Fin v,
      (∑ i : Fin e, if source i = x then f i else 0) =
        ∑ i : Fin e, if target i = x then f i else 0

/-- The twelve edges owned by block `i` of the Goldberg snark with `2 * k + 1` blocks, each as a
pair (tail, head) of vertices (block, label), the labels `0, ..., 7` standing for
`a_i, ..., h_i`. In order they are `a_i b_i`, `b_i a_(i+1)`, `a_i e_i`, `b_i c_i`, `c_i d_i`,
`d_i e_i`, `c_i f_i`, `e_i g_i`, `f_i g_i`, `g_i f_(i+1)`, `d_i h_i`, `h_i h_(i+1)`, block indices
mod `2 * k + 1`. This is the edge list of Lukotka (arXiv:2109.02921), and the gluing of `2 * k + 1`
copies of the Petersen graph minus two vertices at distance two drawn in Figure 4 of
arXiv:1909.09870. -/
def goldbergEdge (k : ℕ) (i : Fin (2 * k + 1)) :
    Fin 12 → (Fin (2 * k + 1) × Fin 8) × (Fin (2 * k + 1) × Fin 8) :=
  ![((i, 0), (i, 1)), ((i, 1), (i + 1, 0)), ((i, 0), (i, 4)), ((i, 1), (i, 2)),
    ((i, 2), (i, 3)), ((i, 3), (i, 4)), ((i, 2), (i, 5)), ((i, 4), (i, 6)),
    ((i, 5), (i, 6)), ((i, 6), (i + 1, 5)), ((i, 3), (i, 7)), ((i, 7), (i + 1, 7))]

/-- Tail of each edge of the Goldberg snark `G_(2k+1)` on `8 * (2 * k + 1)` vertices: edge
`(i, l)` of `goldbergEdge` is numbered `finProdFinEquiv (i, l)` and the vertex (block, label) is
numbered `finProdFinEquiv (block, label)`. -/
def goldbergSource (k : ℕ) (x : Fin ((2 * k + 1) * 12)) : Fin ((2 * k + 1) * 8) :=
  finProdFinEquiv (goldbergEdge k (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2).1

/-- Head of each edge of the Goldberg snark `G_(2k+1)`, numbered as in `goldbergSource`. -/
def goldbergTarget (k : ℕ) (x : Fin ((2 * k + 1) * 12)) : Fin ((2 * k + 1) * 8) :=
  finProdFinEquiv (goldbergEdge k (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2).2

/-- Conjecture 6.2 of arXiv:1909.09870, the question of this problem: for every positive integer
`k` the Goldberg snark `G_(2k+1)` has circular flow number exactly `4 + 1 / (k + 1)` (the least `r`
admitting a circular nowhere-zero `r`-flow), i.e. the upper bound of Proposition 4.3 there is
optimal. Corrected: `main` used to state Conjecture 6.1 of that paper (an order-based lower bound
`4 + 1 / k` for all non-3-edge-colourable cubic graphs of order at most `8 * k + 8`), a different
claim that neither implies nor follows from the Goldberg question. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      IsLeast {r : ℝ | hasCircularFlow (goldbergSource k) (goldbergTarget k) r}
        (4 + 1 / ((k : ℝ) + 1)) := by
  sorry

end OMA.S_arxiv_1909_09870

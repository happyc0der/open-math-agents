import Mathlib

/-!
# The outerplanar volume formula for PQ-type adjacency polytopes

Robert Davis and Tianran Chen, *Computing Volumes of Adjacency Polytopes via
Draconian Sequences*, Conjecture 36 (arXiv v4). https://arxiv.org/abs/2007.11051

For a simple graph G on [N] the PQ-type adjacency polytope is the convex hull of the
points (e_i, e_j) of R^(2N) with i = j or ij an edge of G. Equation (9) of Corollary 35 reads
NVol = ∏ over the blocks B of 2^(1 + S(B)) · ∏ over the bounded faces F of B of deg(v_F),
where deg(v_F) is the degree of v_F in the extended weak dual of B and S(B) is the sum over
F of (deg(v_F) - 3). Corollary 35 proves (9) for the outerplane graphs whose blocks with at
least three vertices arise from a cycle by the subdivision and triangle recurrences;
Conjecture 36 asserts (9) for every outerplane graph.

Encoding.
* Theorem 8: for connected G, NVol equals the number of D(G)-draconian sequences, the weak
  compositions (a_1, ..., a_N) of N - 1 with a_{i_1} + ... + a_{i_k} < |S ∪ N_G(S)| for every
  nonempty S = {i_1, ..., i_k}. A weak composition is a multiset of size N - 1 on Fin N
  (a_i is the multiplicity of i), and `closedNeighbors G S` is S ∪ N_G(S).
* `Outerplanar`: the vertices can be placed on a circle, in the order σ, so that no two edges
  drawn as chords cross (a one-page book embedding, which characterizes outerplanarity).
* Right side. In a block B with at least three vertices of an outerplane graph, the bounded
  faces are exactly the induced cycles of B, two of them share at most one edge, and deg(v_F)
  is the length of F; so (9) does not depend on the embedding. Euler's formula gives
  1 + S(B) = 2(|V(B)| - 1) - |E(B)|, which also holds for a bridge (1 = 2 - 1). For connected
  G the blocks satisfy ∑ (|V(B)| - 1) = N - 1 and ∑ |E(B)| = |E(G)|, and every induced cycle of
  G lies in exactly one block. Hence (9) equals 2^(2(N-1) - |E(G)|) times the product of the
  lengths of the induced cycles of G. An outerplanar graph on N ≥ 2 vertices has at most
  2N - 3 edges, so the subtraction in ℕ does not truncate.
* Scope. Theorem 8 needs G connected; a disconnected outerplane graph reduces to its
  components by Proposition 12 (NVol is multiplicative over disjoint unions), and the right
  side of (9) is a product over components. We take N ≥ 2: for an isolated vertex, (9) as
  written gives the block factor 2^1, while NVol of a point is 1 (compare Corollary 14).

Correction. The previously merged statement was Proposition 10 (the count
C(2(N-1), N-1) - 2k for K_N minus a matching of size k), which the paper proves in a few
lines and whose graphs are not outerplanar for N ≥ 5, whereas the problem posed is
Conjecture 36. Main now states Conjecture 36 for connected outerplanar graphs:
`closedNeighbors` and `Draconian` take an arbitrary graph instead of a matching involution,
and `Outerplanar` and `IsInducedCycle` are new.
-/

namespace OMA.S_arxiv_2007_11051

open Finset

/-- The closed neighbourhood S ∪ N_G(S) of a vertex set S, i.e. the neighbourhood of S in
the bipartite graph D(G) (identifying each vertex with its copy on the other side). -/
def closedNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => ∃ u ∈ S, u = v ∨ G.Adj u v

/-- A multiset s of size n - 1 on Fin n encodes the weak composition of n - 1 into n parts
whose i-th part is the multiplicity of i. It is D(G)-draconian when, for every nonempty S,
the parts indexed by S sum to less than |S ∪ N_G(S)|. -/
def Draconian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Sym (Fin n) (n - 1)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty →
    (((s : Multiset (Fin n)).filter fun v => v ∈ S).card) < (closedNeighbors G S).card

/-- G is outerplanar: with the vertices placed on a circle in the order σ, no two edges
drawn as chords cross. Chords ab and cd cross exactly when, for a suitable orientation of
the two edges, σ a < σ c < σ b < σ d. -/
def Outerplanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Fin n ≃ Fin n, ∀ a b c d : Fin n, G.Adj a b → G.Adj c d →
    ¬ (σ a < σ c ∧ σ c < σ b ∧ σ b < σ d)

/-- C is the vertex set of an induced (chordless) cycle of G: every vertex of C has exactly
two neighbours in C and the subgraph induced on C is connected. -/
def IsInducedCycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) : Prop :=
  (∀ v ∈ C, (C.filter (G.Adj v)).card = 2) ∧ (G.induce (C : Set (Fin n))).Connected

/-- Decidability of `IsInducedCycle`, used to form the finite set of induced cycles. -/
instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidablePred (IsInducedCycle G) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Conjecture 36 for connected outerplanar graphs on at least two vertices: the number of
D(G)-draconian sequences, which is NVol of the PQ-type adjacency polytope by Theorem 8,
equals 2^(2(N-1) - |E(G)|) times the product of the lengths of the induced cycles of G;
this is Equation (9). -/
theorem main : ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    2 ≤ N → G.Connected → Outerplanar G →
    Nat.card {s : Sym (Fin N) (N - 1) // Draconian G s} =
      2 ^ (2 * (N - 1) - G.edgeFinset.card) *
        ∏ C ∈ univ.filter (IsInducedCycle G), C.card := by
  sorry

end OMA.S_arxiv_2007_11051

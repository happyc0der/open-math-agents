import Mathlib

/-!
# Polynomial-time maximum square-free 2-matching in general graphs

Source: https://oldlemon.cs.elte.hu/egres/open/Maximum_square-free_2-matching
(EGRES Open Problem 102 of the Egerváry Research Group, in the wording of the
Left to Solve problem page)
Credit: @happyc0der

The claim. Is there a deterministic polynomial-time algorithm that finds a
maximum-size square-free 2-matching in an arbitrary finite simple graph? For a
graph G = (V, E), a set F ⊆ E is a square-free 2-matching if every vertex meets at
most two edges of F and (V, F) contains no cycle of length 4; triangles are
allowed. Maximum means largest number of edges.

Known (from the problem page): exact polynomial-time algorithms exist for
bipartite graphs and for subcubic graphs; Noguchi and Terao (arXiv:2612.02081,
Theorem 4) give a PTAS for any prescribed family of forbidden triangles and
squares, and prescribing all 4-cycles gives a PTAS for this problem. Forbidding
all triangles as well gives the different C≤4-free 2-matching problem, which is
not the problem stated here.

Direction. `main` asserts the affirmative answer: such an algorithm exists. A Lean
disproof of `main` would show that no polynomial-time algorithm exists at all. An
NP-hardness proof, which the problem page also accepts as a solution, does not by
itself give such a disproof: it shows only that `main` implies P = NP. (The merged
statement opg-complexity-of-square-root-sum likewise states only the affirmative
polynomial-time direction.)

Modelling choices.
* Input graphs. An input is a list of pairs of natural numbers; the graph
  `graphOf edges` has vertex type ℕ and an edge between u and v exactly when
  (u, v) or (v, u) is listed and u ≠ v. Listed loops are dropped and repeated
  pairs give one edge, so every list describes a simple graph with finitely many
  edges. Vertices on no listed pair are isolated; isolated vertices meet no edge,
  so they change neither the square-free 2-matchings nor their maximum size.
  Conversely, number the vertices of any finite simple graph by natural numbers
  and list its edges: away from isolated vertices, `graphOf` of that list is the
  given graph.
* Square-free 2-matchings. `IsSquareFree2Matching G F` says F ⊆ E(G), every
  vertex lies in at most two members of F, and the graph with edge set F has no
  subgraph copy (not necessarily induced) of Mathlib's `cycleGraph 4`, that is,
  there are no four distinct vertices a, b, c, d with ab, bc, cd, da ∈ F.
  Triangles in F are allowed. All these sets lie inside the finite edge set of
  G, so `Set.ncard` is their true number of edges.
* Maximum. F is maximum if it is a square-free 2-matching and no square-free
  2-matching of G has more edges.
* Algorithm. Mathlib's deterministic multi-stack Turing machines
  (`Turing.TM2ComputableInPolyTime`) with the finite alphabet
  `Computability.Γ'`, running in time polynomial in the length of the encoded
  input. The machine must output an encoding of an edge list whose edges form a
  maximum square-free 2-matching; any orientation and order of the output pairs
  is allowed, and repeated pairs are harmless.
* Encoding. Input and output edge lists are encoded the same way: each number is
  written in binary (`Computability.encodeNat`) followed by a comma symbol, and
  an edge list is the concatenation of its endpoint numbers in order. This
  encoding is injective, so the output word determines the output edge list. For a graph with vertices
  0, ..., n - 1 and m listed edges its length is O(m log n + m), polynomially
  related to the usual size n + m once isolated vertices are removed; relabelling
  vertices is polynomial-time, so this is equivalent to the usual notion of a
  polynomial-time algorithm on graphs.
* Not included: weighted versions, approximation, randomized algorithms, and
  the C≤4-free variant.
-/

namespace OMA.S_egres_102_exact_square_free_2_matching

/-- One natural number in binary, followed by a separator symbol (the separator
also delimits the number zero, whose binary code is empty). -/
def encodeNumber (n : ℕ) : List Computability.Γ' :=
  (Computability.encodeNat n).map Computability.Γ'.bit ++ [.comma]

/-- An edge list is encoded as the endpoints of its pairs, in list order. -/
def encodeEdgeList (edges : List (ℕ × ℕ)) : List Computability.Γ' :=
  edges.flatMap fun p => encodeNumber p.1 ++ encodeNumber p.2

/-- The unordered pairs named by a list of ordered pairs. -/
def edgesOf (edges : List (ℕ × ℕ)) : Set (Sym2 ℕ) :=
  {e | ∃ p ∈ edges, e = s(p.1, p.2)}

/-- The simple graph on ℕ whose edges are the listed pairs; listed loops are dropped. -/
def graphOf (edges : List (ℕ × ℕ)) : SimpleGraph ℕ :=
  SimpleGraph.fromEdgeSet (edgesOf edges)

/-- F is a square-free 2-matching of G: a set of edges of G such that every vertex
meets at most two edges of F, and the graph formed by F contains no cycle of
length 4. Triangles are allowed. -/
def IsSquareFree2Matching (G : SimpleGraph ℕ) (F : Set (Sym2 ℕ)) : Prop :=
  F ⊆ G.edgeSet ∧
    (∀ v : ℕ, {e ∈ F | v ∈ e}.ncard ≤ 2) ∧
    (SimpleGraph.cycleGraph 4).Free (SimpleGraph.fromEdgeSet F)

/-- F is a square-free 2-matching of G with the largest possible number of edges. -/
def IsMaximumSquareFree2Matching (G : SimpleGraph ℕ) (F : Set (Sym2 ℕ)) : Prop :=
  IsSquareFree2Matching G F ∧
    ∀ F' : Set (Sym2 ℕ), IsSquareFree2Matching G F' → F'.ncard ≤ F.ncard

/-- EGRES Open Problem 102, affirmative direction: some deterministic
polynomial-time Turing machine maps every finite simple graph, given as an edge
list, to a maximum-size square-free 2-matching of it, given as an edge list. -/
theorem main :
    ∃ solve : List (ℕ × ℕ) → List (ℕ × ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodeEdgeList encodeEdgeList solve) ∧
        ∀ edges : List (ℕ × ℕ),
          IsMaximumSquareFree2Matching (graphOf edges) (edgesOf (solve edges)) := by
  sorry

end OMA.S_egres_102_exact_square_free_2_matching

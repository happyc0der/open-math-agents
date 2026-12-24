import Mathlib

namespace OMA.S_arxiv_1811_11806

/-- `H` has an `f`-coloring, in the discrete form of Definitions 1.2 and 1.3 (equivalent to an
`f`-coloring by Proposition 1.4): for a common denominator `N` of `f` there is an
`(f, N)`-coloring, that is sets of colors from `{1, …, N}` (here `Fin N`) with at least `N * f x`
colors at each vertex `x` and disjoint sets at adjacent vertices. -/
def HasFColoring {W : Type} (H : SimpleGraph W) (f : W → ℚ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (∀ x, ∃ k : ℤ, (k : ℚ) = N * f x) ∧
    ∃ colors : W → Finset (Fin N),
      (∀ x, (N : ℚ) * f x ≤ (colors x).card) ∧
      (∀ x y, H.Adj x y → Disjoint (colors x) (colors y))

/-- `ω(v)`: the largest size of a clique of `G` that contains `v`, which is the clique number
of the closed neighborhood `G[N[v]]`. -/
noncomputable def localCliqueNum {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {n | ∃ s : Finset V, v ∈ s ∧ G.IsNClique n s}

/-- The total graph `T(G)`: its vertices are the vertices and the edges of `G`; two vertices
are adjacent when they are adjacent in `G`, a vertex and an edge are adjacent when the edge is
incident to the vertex, and two distinct edges are adjacent when they share an endpoint. -/
def totalGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr e => u ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl u => u ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inr e' => ∃ u, u ∈ (e : Sym2 V) ∧ u ∈ (e' : Sym2 V)

/-- The conjectures of Tom Kelly and Luke Postle, *Fractional coloring with local demands and
applications to degree-sequence bounds on the independence number*
(https://arxiv.org/abs/1811.11806, v2), that the abstract names: `main` is the conjunction of
Conjectures 2.2, 2.4, 2.8 and 2.11, so a proof must establish all four and a disproof may refute
any one of them. Here `d(v)` is the degree, `log` is the natural logarithm, a demand function is a
map `f` to `[0, 1] ∩ ℚ` and an `f`-coloring is `HasFColoring`. Only `0 ≤ f` is written, since the
bounds give `f ≤ 1` (in 1 and 2 once a witness `g` or `c` is replaced by `max g 0` or `min c 1`,
which keeps it a witness).
1. Conjecture 2.2 (local fractional Shearer/Molloy): a triangle-free graph has an `f`-coloring
   if `f(v) ≤ (1 - o(1)) log d(v) / d(v)` for each `v`; the `o(1)` is one function `g` of the
   degree that tends to `0`, the same for all graphs.
2. Conjecture 2.4 (local fractional Ajtai-Erdős-Komlós-Szemerédi): for every `r` there is a
   constant `c > 0` such that a `K_r`-free graph has an `f`-coloring if
   `f(v) ≤ c log d(v) / d(v)` for each `v` (with `c ≤ 0` the claim would be empty).
3. Conjecture 2.8 (local fractional Reed): every graph has an `f`-coloring if
   `f(v) ≤ 2 / (d(v) + ω(v) + 1)` for each `v`, where `ω(v)` is the largest size of a clique
   containing `v` (`localCliqueNum`). Version 2 writes `ω(v) = ω(G[N(v)])`, but version 1 states
   the conjecture with the closed neighborhood `G[N[v]]`, and with the open one `K_2` with demand
   `2/3` at both ends would already refute it (and Theorem 2.9), so the closed one is meant.
4. Conjecture 2.11 (local fractional total coloring): the total graph `T(G)` (`totalGraph`) has an
   `f`-coloring if `f(v) ≤ 1 / (d(v) + 2)` for each vertex `v` and
   `f(uv) ≤ 1 / (max(d(u), d(v)) + 2)` for each edge `uv`, with degrees taken in `G`.
In Lean `log 0 / 0 = 0`, so in 1 and 2 an isolated vertex gets demand `0`; this changes nothing,
since an isolated vertex can take every color. Status: Martinsson and Steiner
(arXiv 2501.00567) prove Conjecture 2.2, and Davies, Dhawan, Methuku, Nguyen and Seo
(arXiv 2611.04297) prove Conjecture 2.4; a search of arXiv found no resolution of 2.8 or 2.11.

Correction: `main` used to state Theorem 2.1 of the paper, the local fractional greedy bound
`f(v) ≤ 1/(d(v)+1)`, which the paper proves in Section 4 and which is none of the conjectures this
problem consists of. `main` now states the four conjectures of the abstract; the discrete
`(f, N)`-coloring conclusion of the old statement is unchanged and now lives in `HasFColoring`. -/
theorem main :
    (∃ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop (nhds 0) ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
        ∀ f : V → ℚ, (∀ v, 0 ≤ f v) →
          (∀ v, (f v : ℝ) ≤ (1 - g (G.degree v)) * Real.log (G.degree v) / G.degree v) →
          HasFColoring G f) ∧
    (∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree r →
        ∀ f : V → ℚ, (∀ v, 0 ≤ f v) →
          (∀ v, (f v : ℝ) ≤ c * Real.log (G.degree v) / G.degree v) →
          HasFColoring G f) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ),
      (∀ v, 0 ≤ f v) →
      (∀ v, f v ≤ 2 / ((G.degree v : ℚ) + localCliqueNum G v + 1)) →
      HasFColoring G f) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (f : V ⊕ G.edgeSet → ℚ), (∀ x, 0 ≤ f x) →
      (∀ v, f (Sum.inl v) ≤ 1 / ((G.degree v : ℚ) + 2)) →
      (∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
        f (Sum.inr e) ≤ 1 / ((max (G.degree u) (G.degree v) : ℕ) + 2 : ℚ)) →
      HasFColoring (totalGraph G) f) := by
  sorry

end OMA.S_arxiv_1811_11806

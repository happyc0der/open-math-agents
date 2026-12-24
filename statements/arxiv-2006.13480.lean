import Mathlib

/-!
# Regular Euler graphs with exactly three types of cycles mod 4

Source: https://arxiv.org/abs/2006.13480
Suryaprakash Nagoji Rao, Eulers Graph World -- More Conjectures On Gracefulness
Boundaries-III (arXiv v1, 24 Jun 2020).

Abstract: As a special case, we conjecture that regularity is nonexistent in all four cases
for graphs of order p>5. That is, regular Euler graphs of order p>5 with exactly three types
of cycles don't exist. In other words, a regular Euler graph of order p>5 with three types of
cycles has a cycle of fourth type.

The four cases are the classes ε012, ε013, ε023, ε123 (cycle types (0,1,2), (0,1,3), (0,2,3),
(1,2,3)). In the body of the paper the claim is Conjectures 3, 6, 9 and 12, one per class, with
order bounds p>7, p>5, p>7, p>8; the abstract states p>5 for all four. An exhaustive search
finds no connected regular graph of even degree on 6 to 11 vertices with exactly three cycle
types, so in particular the uniform bound gives the same statement. The bound excludes K5
(Observation 6): it is regular of degree 4 with cycle types 0, 1, 3.

Here (Introduction and section Euler graphs of the paper): a graph is finite, undirected,
without loops and multiple edges, and unless otherwise stated a graph is connected; Euler
graphs are characterized by the simple criterion that all nodes are of even degree; and ε ijk
is the class of Euler graphs with only cycles Cn, n ≡ i, j or k (mod 4), with at least one
cycle of each of the three types.

Formalization notes.
* A graph of order p is a `SimpleGraph (Fin p)`.
* `HasCycle G k` says that G contains a cycle C_k (k ≥ 3) as a subgraph: k distinct
  vertices f 0, ..., f (k-1) with f i adjacent to f (i+1), indices mod k (`finRotate k`).
  Cycles here are subgraphs, not necessarily induced, as in the paper.
* An Euler graph is connected with every degree even; regular means all degrees are equal.
* `{r | ∃ k, HasCycle G k ∧ k % 4 = r}` is the set of cycle types of G. It lies in
  {0, 1, 2, 3}, so its `ncard` is its number of elements, and an Euler graph G belongs to one
  of the four classes ε ijk exactly when this number is 3.
* The conjecture: no regular Euler graph of order p > 5 has exactly three cycle types.

Correction: the previous main was Conjecture 5 (every graph of order p>5 in ε013 has a node of
degree two): only the class ε013, no regularity hypothesis, and the conclusion that some vertex
has degree 2. That is one case of the stronger related conjecture, not the regular nonexistence
claim of the abstract that the problem asks about, and it is false: two copies of K5 sharing a
vertex lie in ε013 with degrees 4 and 8, which is how the recorded disproof refuted it without
touching regular graphs. Now main assumes regularity and covers all four classes by asking that
the set of cycle types not have exactly three elements; the definition InE013 is dropped and
HasCycle is unchanged.
-/

namespace OMA.S_arxiv_2006_13480

/-- G contains a cycle of length k as a subgraph. -/
def HasCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i : Fin k, G.Adj (f i) (f (finRotate k i))

/-- Conjectures 3, 6, 9 and 12 of the paper, as stated together in its abstract: a regular
Euler graph of order p > 5 does not have exactly three types of cycles mod 4. -/
theorem main : ∀ (p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj],
    5 < p → G.Connected → (∀ v, Even (G.degree v)) → (∃ d, ∀ v, G.degree v = d) →
    {r : ℕ | ∃ k, HasCycle G k ∧ k % 4 = r}.ncard ≠ 3 := by
  sorry

end OMA.S_arxiv_2006_13480

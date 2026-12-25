import Mathlib

/-!
# Complexity of deciding three-agent EF1 and transfer-stable allocation existence under graph cut valuations

Source: https://arxiv.org/abs/2511.03629 (H. Hosseini, S. Pathak, Y. Zhou, Non-Monotonicity in
Fair Division of Graphs, AAAI 2026), Section 5, as posed in the Left to Solve community proposal
cut-valuation-three-agent-ef1-transfer-stability-complexity.
Credit: @happyc0der

## The question

The entry asks: Does there exist a deterministic polynomial-time algorithm that, given a finite
simple undirected graph G = (V, E) with |V| ≥ 3 and δ(G) ≥ 1, decides whether V admits a
3-agent allocation A = (A_1, A_2, A_3) that is simultaneously EF1 and TS under v_G (or is this
decision problem NP-complete)?

The paper (Section 5, Concluding Remarks) lists it as future work: understanding the complexity
of deciding whether a given instance admits an EF1 allocation satisfying a target efficiency
criterion X ∈ {TS, PO, SO} is an interesting future direction. For X = TS only three agents
matter: EF1 + TS allocations always exist for one agent, for two agents (Proposition 1) and for
at least four agents (Theorem 2), but not always for three agents (Theorem 1: K_{2,d} with d odd,
d ≥ 3).

Definitions (entry, and paper Section 2):
* the cut valuation v_G(S) is the number of edges with one end in S and the other in V \ S;
  all three agents value bundles by v_G;
* an allocation is an ordered partition (A_1, A_2, A_3) of V into pairwise disjoint sets whose
  union is V (a part may a priori be empty);
* EF1: for all agents i, j with v_G(A_j) > v_G(A_i) there is o ∈ A_j with
  v_G(A_i) ≥ v_G(A_j \ {o});
* TS: there are no distinct agents i, j and item o ∈ A_i with v_G(A_i \ {o}) ≥ v_G(A_i) and
  v_G(A_j ∪ {o}) ≥ v_G(A_j), with at least one of the two inequalities strict.

## Modelling choices

* Graphs. The vertex set is `Fin n` (any finite vertex set can be numbered, and the question is
  invariant under renaming vertices); the graph is a Mathlib `SimpleGraph (Fin n)`.
* Cut value. `cutValue G S` is the number of elements of Mathlib's `G.interedges S Sᶜ`, the
  ordered pairs (u, w) with u ∈ S, w ∉ S and u adjacent to w. A crossing edge has exactly one
  end in S, so it gives exactly one such pair: this is the paper's formula
  v(S) = |{(o, o') ∈ E : o ∈ S, o' ∈ V \ S}|. Values are natural numbers, so all comparisons are
  the usual integer ones.
* Allocations. An allocation is a map `A : Fin n → Fin 3` sending each vertex to its agent;
  `bundle A i` is the set of vertices sent to agent i. These maps are exactly the ordered
  partitions of V into three (possibly empty) parts. The paper also says that it considers
  allocations in which every agent receives an item; the entry notes that for three agents,
  |V| ≥ 3 and δ(G) ≥ 1 every EF1 + TS allocation already has three non-empty parts, so this
  changes nothing (also checked exhaustively on all graphs with at most 5 vertices).
* EF1 and TS are stated literally as above, with A_j \ {o} written `(bundle A j).erase o` and
  A_j ∪ {o} written `insert o (bundle A j)`. EF1 quantifies over all pairs i, j (the case i = j
  is vacuous). TS quantifies over distinct i, j as in the entry; the paper writes for every
  i, j, and the extra case i = j would only forbid o ∈ A_i with v_G(A_i \ {o}) > v_G(A_i), which
  under δ(G) ≥ 1 with three agents already follows from TS for distinct agents (Lemma 2 of the
  paper; also checked exhaustively on all graphs with at most 5 vertices).
* Instances. The input class is the one of the entry: at least 3 vertices and every vertex of
  degree at least 1 (`3 ≤ n`, and `1 ≤ G.degree v` for every v).
* Decision problem. As in the merged statement beltway-ring-distances-polynomial-time, the
  problem is a language over `List Bool`. The code `encGraph G` of a graph on `Fin n` is n written
  in unary (n copies of true, then false) followed by the n × n adjacency matrix row by row. This
  code is injective, and its length n + 1 + n² is polynomially related to the usual size
  |V| + |E| of a graph without isolated vertices (there |V| ≤ 2|E|). `EF1TSLang` holds exactly
  at the codes of graphs in the input class that admit an allocation that is both EF1 and TS.
  Every other string (not a code, or the code of a graph with fewer than 3 vertices or with an
  isolated vertex) is a no-instance. Recognising the codes of graphs in the input class takes
  polynomial time, and K_{2,3} is a fixed no-instance of the input class (Theorem 1), so
  membership of this language in P, and its NP-hardness, are equivalent to the same properties
  of the problem restricted to the input class. The `DecidableRel` witness in `EF1TSLang` only
  serves to compute the code and the cut values; any two such witnesses are equal.
* Complexity classes. Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime`
  (deterministic multi-stack Turing machines, here with input and output alphabet `Bool`, with a
  step bound that is a polynomial in the input length). `InP L`: some such machine computes the characteristic
  function of L. `InNP L`: a language decided in polynomial time verifies L with certificates of
  polynomial length (`pairCode s c` is a self-delimiting code of the pair (s, c)). `NPHard L`:
  every language in NP reduces to L by a polynomial-time many-one (Karp) reduction.

## What main asserts

`main : InP EF1TSLang ∨ NPHard EF1TSLang`: the problem has a deterministic polynomial-time
algorithm, or it is NP-hard. Membership in NP is immediate (given the 3-partition, EF1 and TS
are checked in O(|V| + |E|) time, as the entry notes), so NP-hard is the same as NP-complete
here, and main is exactly the dichotomy of the question. The source conjectures neither side. A
proof of main settles the question; a disproof would show that the problem is neither in P nor
NP-complete (which would in particular imply P ≠ NP).

## Status

Open (entry, and paper Section 5). Known: EF1 + SO, hence EF1 + TS, allocations always exist on
forests (Theorem 4); EF1 + weak TS allocations always exist (Theorem 3); for three agents EF1 + TS
allocations fail to exist on K_{2,d} for every odd d ≥ 3 (Theorem 1).
-/

namespace OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity

/-- The cut value v_G(S): the number of edges of `G` with exactly one end in `S`, counted as the
ordered pairs (u, w) with u ∈ S, w ∉ S and u adjacent to w (one pair per crossing edge). -/
def cutValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  (G.interedges S Sᶜ).card

/-- The bundle of agent `i` under the allocation `A`: the vertices that `A` gives to `i`. -/
def bundle {n : ℕ} (A : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun v => A v = i

/-- EF1 for the three agents, all with valuation v_G: whenever v_G(A_j) > v_G(A_i), some item
o ∈ A_j satisfies v_G(A_i) ≥ v_G(A_j \ {o}). -/
def IsEF1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Fin n → Fin 3) : Prop :=
  ∀ i j : Fin 3, cutValue G (bundle A i) < cutValue G (bundle A j) →
    ∃ o ∈ bundle A j, cutValue G ((bundle A j).erase o) ≤ cutValue G (bundle A i)

/-- Transfer stability: there are no distinct agents i, j and item o ∈ A_i with
v_G(A_i \ {o}) ≥ v_G(A_i) and v_G(A_j ∪ {o}) ≥ v_G(A_j), at least one inequality strict. -/
def IsTransferStable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Fin n → Fin 3) : Prop :=
  ¬ ∃ i j : Fin 3, i ≠ j ∧ ∃ o ∈ bundle A i,
    cutValue G (bundle A i) ≤ cutValue G ((bundle A i).erase o) ∧
    cutValue G (bundle A j) ≤ cutValue G (insert o (bundle A j)) ∧
    (cutValue G (bundle A i) < cutValue G ((bundle A i).erase o) ∨
      cutValue G (bundle A j) < cutValue G (insert o (bundle A j)))

/-- The code of a graph on `Fin n`: `n` in unary (`n` copies of `true`, then `false`), followed
by the adjacency matrix row by row (the entry in row `i`, column `j` is `true` exactly when `i`
and `j` are adjacent). -/
def encGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  List.replicate n true ++ false :: (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => decide (G.Adj i j)

/-- The decision problem as a language: the codes of the graphs with at least 3 vertices and
minimum degree at least 1 whose vertex set has an allocation to three agents that is both EF1
and transfer stable under the cut valuation. -/
def EF1TSLang (s : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    s = encGraph G ∧ 3 ≤ n ∧ (∀ v, 1 ≤ G.degree v) ∧
      ∃ A : Fin n → Fin 3, IsEF1 G A ∧ IsTransferStable G A

/-- A language is decided in polynomial time by a deterministic (multi-stack) Turing machine. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) ∧
      ∀ s, L s ↔ f s = true

/-- Self-delimiting code of the pair `(s, c)`: `s` with every bit doubled, then `true, false`,
then `c`. -/
def pairCode (s c : List Bool) : List Bool :=
  (s.flatMap fun b => [b, b]) ++ [true, false] ++ c

/-- A language is in NP: a polynomial-time decidable verifier accepts some certificate of
polynomial length exactly for the strings of the language. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ V : List Bool → Prop, InP V ∧ ∃ p : Polynomial ℕ,
    ∀ s, L s ↔ ∃ c : List Bool, c.length ≤ p.eval s.length ∧ V (pairCode s c)

/-- A polynomial-time many-one (Karp) reduction from `L₁` to `L₂`. -/
def PolyReduces (L₁ L₂ : List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
      ∀ s, L₁ s ↔ L₂ (f s)

/-- A language is NP-hard: every language in NP reduces to it in polynomial time. -/
def NPHard (L : List Bool → Prop) : Prop :=
  ∀ L' : List Bool → Prop, InNP L' → PolyReduces L' L

/-- Hosseini, Pathak and Zhou, Section 5 (open): deciding whether a graph with at least 3 vertices
and minimum degree at least 1 has an allocation of its vertices to three agents that is EF1 and
transfer stable under the cut valuation can be done in deterministic polynomial time, or the
problem is NP-hard (equivalently NP-complete, membership in NP being immediate). -/
theorem main : InP EF1TSLang ∨ NPHard EF1TSLang := by
  sorry

end OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity

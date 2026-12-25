import Mathlib

/-!
# Polynomial-time solvability of Minimum Aged Labeling between diameter and twice diameter plus two

Source: https://arxiv.org/abs/2504.16837
(D. Carnevale, G. D'Angelo, M. Olsen, Approximating Optimal Labelings for Temporal Connectivity,
AAAI 2025, https://doi.org/10.1609/aaai.v39i25.34849; Section 2, Theorem 10, Table 1 and
Section 7), via the community proposal minimum-aged-labeling-diameter-gap-complexity.
Credit: @happyc0der

## The claim

Section 7 of the source: It remains open whether MAL is NP-hard when D_G < a < 2D_G + 2.
Table 1 there lists a = D_G as NP-hard (and hard to approximate), D_G < a < 2D_G + 2 as open,
and a ≥ 2D_G + 2 as polynomial-time solvable (Theorem 10 (iii)).

The problem page asks: Is there a constant c ≥ 1 and a deterministic algorithm that, given a
finite connected simple graph G = (V, E) with |V| ≥ 2, an integer a with D_G + 1 ≤ a ≤ 2D_G + 1,
and an integer k with 0 ≤ k ≤ a|E|, decides whether κ(G, a) ≤ k in time (|V| + |E|)^c?
Alternatively, prove this problem NP-hard (a reduction for a subfamily inside the window
suffices). Here D_G is the diameter, [a] = {1, …, a}, an age-a temporal labeling is a map
λ : E → 2^[a] of size |λ| = Σ_e |λ(e)|, a strict temporal path from u to v ≠ u is a simple path
u = v_0, …, v_ℓ = v with times t_i ∈ λ({v_(i-1), v_i}) and 1 ≤ t_1 < t_2 < ⋯ < t_ℓ ≤ a,
(G, λ) is temporally connected if every ordered pair u ≠ v has a strict temporal path, and
κ(G, a) = min {|λ| : (G, λ) is temporally connected}. (The same definitions as Section 2 and
Definition 1 of the source, where λ : E → 2^(ℕ \ {0}) has largest label at most a.)

## What `main` asserts

`main : InP ∨ NPHard`. Either the decision problem restricted to the window D_G + 1 ≤ a ≤
2D_G + 1 is solvable in deterministic polynomial time (`InP`), or it is NP-hard under
polynomial-time many-one reductions whose outputs all lie inside the window (`NPHard`). A proof
of either disjunct answers the question, in the way the problem page allows. A disproof of
`main` would show that the problem is neither; since the problem is in NP (a labeling of size at
most a|E| is a certificate), that would in particular prove P ≠ NP.

## Modelling choices

* An instance `x : Inst` is `(n, edges, a, k)`. The vertices are `Fin n`; each listed pair of
  natural numbers is read as an unordered edge, and `Inst.graph` is `SimpleGraph.fromRel` of
  the list. `Inst.EdgeOK` asks that endpoints are vertices, that there are no loops and that no
  unordered pair is listed twice, so the graph has exactly `edges.length` edges and
  |E| = `edges.length`.
* `Inst.Valid` is the window of the question: `EdgeOK`, `2 ≤ n`, `SimpleGraph.Connected`,
  `diam + 1 ≤ a ≤ 2 * diam + 1` with Mathlib's `SimpleGraph.diam` (the greatest distance of a
  connected finite graph), and `k ≤ a * |E|`. As `k : ℕ`, the bound `0 ≤ k` is automatic.
  In the window a > D_G, so labeling every edge with [D_G] is temporally connected and κ(G, a)
  is a minimum over a nonempty finite set of values.
* A labeling is `lam : Sym2 (Fin n) → Finset ℕ` with every label in `Finset.Icc 1 a` = [a].
  Its values off the edges play no role: walks only use edges, and the size `labelCount` sums
  `(lam e).card` over the edges of the graph only. So such labelings are exactly the source's
  λ : E → 2^[a].
* A strict temporal path from `u` to `v` is a Mathlib walk `p : G.Walk u v` with `p.IsPath`
  (no repeated vertex, the source's simple path) together with a list of times `ts` such that
  `List.Forall₂ (fun e t => t ∈ lam e) p.edges ts` (one time per edge, in the order the edges
  are traversed, each a label of its edge) and `ts.Pairwise (· < ·)` (strictly increasing).
  Since all labels lie in [a], 1 ≤ t_1 and t_ℓ ≤ a hold automatically.
* `TemporallyConnected` quantifies over all ordered pairs `u ≠ v`.
* `MALDec x` says κ(G, a) ≤ k, stated without naming the minimum: some labeling with labels in
  [a] is temporally connected and has size at most k.
* Machine model: Mathlib's `Turing.TM2ComputableInPolyTime` (deterministic multi-stack Turing
  machines, running time polynomial in the length of the encoded input), with the prefix-free
  binary encodings of the merged statement e-mdt-complexity: `frame`, `encNat`, `encList`,
  `encPair`, `encBool`; an instance is encoded as n, the edge list, a and k. The encoding is
  injective. (`FinTM2` may use stack alphabets that are infinite types, but every pushed symbol
  is a function of the finite internal state, so only finitely many symbols ever occur.)
* Time bound: for a valid instance, n ≤ |E| + 1 (connectivity), a ≤ 2D_G + 1 ≤ 2n and
  k ≤ a|E|, so the length L of the encoding satisfies |E| ≤ L ≤ C (|V| + |E|)^2 for a constant
  C. Hence time polynomial in L on valid instances is the same class as time (|V| + |E|)^c of
  the question. The machine in `InP` must halt within its polynomial bound on the encoding of
  every instance, valid or not, but its answer is only constrained on valid instances
  (validity itself is decidable in polynomial time, so this costs nothing).
* `InNP L`: a polynomial-time TM2 verifier with polynomially bounded binary witnesses, as in
  e-mdt-complexity. `NPHard`: every NP language has a polynomial-time many-one (Karp) reduction
  to `MALDec` whose outputs are all valid instances; so a hardness reduction onto a subfamily
  inside the window suffices, as the problem page allows. Karp reductions are the standard
  notion of NP-hardness for decision problems; a hardness proof by a Cook (Turing) reduction
  only would not establish `NPHard`.
* Not included: the approximation questions of Section 7 (lower bounds when D_G < a < 2R_G),
  and values of a outside the window (a = D_G is NP-hard, a ≥ 2D_G + 2 is polynomial).
-/

namespace OMA.S_minimum_aged_labeling_diameter_gap_complexity

/-- An instance: `n` vertices `0, …, n-1`, a list of edges, the maximum allowed age `a`, and the
label budget `k`. -/
structure Inst where
  /-- the number of vertices; the vertex set is `Fin n` -/
  n : ℕ
  /-- the edges, each a pair of vertex numbers read as an unordered pair -/
  edges : List (ℕ × ℕ)
  /-- the maximum allowed age `a` -/
  age : ℕ
  /-- the label budget `k` -/
  budget : ℕ

/-- The simple graph on `Fin x.n` whose edges are the (unordered) pairs listed in `x.edges`. -/
def Inst.graph (x : Inst) : SimpleGraph (Fin x.n) :=
  SimpleGraph.fromRel fun i j => ((i : ℕ), (j : ℕ)) ∈ x.edges

instance (x : Inst) : DecidableRel x.graph.Adj := by
  unfold Inst.graph; infer_instance

/-- The edge list is well formed: endpoints are vertices, there are no loops, and no unordered
pair is listed twice (so `x.graph` has exactly `x.edges.length` edges). -/
def Inst.EdgeOK (x : Inst) : Prop :=
  (∀ p ∈ x.edges, p.1 < x.n ∧ p.2 < x.n ∧ p.1 ≠ p.2) ∧
    (x.edges.map fun p => s(p.1, p.2)).Nodup

/-- The instances the question is about: a connected simple graph with at least two vertices
and diameter `D`, an age `a` with `D + 1 ≤ a ≤ 2 * D + 1`, and a budget `k ≤ a * |E|`. -/
def Inst.Valid (x : Inst) : Prop :=
  x.EdgeOK ∧ 2 ≤ x.n ∧ x.graph.Connected ∧
    x.graph.diam + 1 ≤ x.age ∧ x.age ≤ 2 * x.graph.diam + 1 ∧
    x.budget ≤ x.age * x.edges.length

/-- The walk `p` can be traversed as a strict temporal walk under the labeling `lam`: there are
times `t₁ < t₂ < ⋯ < t_ℓ`, one for each edge of `p` in order, with `tᵢ` a label of the `i`-th
edge. -/
def IsStrictTemporal {V : Type} {G : SimpleGraph V} (lam : Sym2 V → Finset ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  ∃ ts : List ℕ, List.Forall₂ (fun e t => t ∈ lam e) p.edges ts ∧ ts.Pairwise (· < ·)

/-- `(G, lam)` is temporally connected: every ordered pair of distinct vertices is joined by a
path (no repeated vertex) that is a strict temporal walk under `lam`. -/
def TemporallyConnected {V : Type} (G : SimpleGraph V) (lam : Sym2 V → Finset ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ IsStrictTemporal lam p

/-- The size `|λ| = Σ_{e ∈ E} |λ(e)|` of a labeling (only edges of the graph count). -/
def labelCount (x : Inst) (lam : Sym2 (Fin x.n) → Finset ℕ) : ℕ :=
  ∑ e ∈ x.graph.edgeFinset, (lam e).card

/-- The decision problem `κ(G, a) ≤ k`: some labeling with all labels in `[a] = {1, …, a}`
makes the graph temporally connected and has size at most `k`. -/
def MALDec (x : Inst) : Prop :=
  ∃ lam : Sym2 (Fin x.n) → Finset ℕ,
    (∀ e, lam e ⊆ Finset.Icc 1 x.age) ∧ TemporallyConnected x.graph lam ∧
      labelCount x lam ≤ x.budget

/-- Prefix-free self-delimiting framing of a bitstring. -/
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  frame ((Nat.digits 2 n).map (fun d => d == 1))

/-- Prefix-free encoding of a list given a prefix-free element encoding. -/
def encList {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (fun x => true :: e x) ++ [false]

/-- Binary encoding of an edge (a pair of vertex numbers). -/
def encEdge (p : ℕ × ℕ) : List Bool :=
  encNat p.1 ++ encNat p.2

/-- Binary encoding of an instance `(n, edges, a, k)`. -/
def encInst (x : Inst) : List Bool :=
  encNat x.n ++ encList encEdge x.edges ++ encNat x.age ++ encNat x.budget

/-- Binary encoding of a pair of bitstrings (framed first component followed by the second). -/
def encPair (p : List Bool × List Bool) : List Bool :=
  frame p.1 ++ p.2

/-- Binary encoding of a Boolean value. -/
def encBool (b : Bool) : List Bool := [b]

/-- The decision problem is solvable in deterministic polynomial time on the instances of the
window: one polynomial-time algorithm answers `MALDec` correctly on every valid instance. -/
def InP : Prop :=
  ∃ f : Inst → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encInst encBool f) ∧
    ∀ x : Inst, x.Valid → (f x = true ↔ MALDec x)

/-- A binary language lies in NP if it has a polynomial-time TM2 verifier with a polynomially
bounded binary witness. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

/-- The decision problem is NP-hard inside the window: every NP language has a polynomial-time
many-one (Karp) reduction to `MALDec` whose outputs are all valid instances. -/
def NPHard : Prop :=
  ∀ L : List Bool → Prop, InNP L →
    ∃ f : List Bool → Inst,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encInst f) ∧
      ∀ w : List Bool, (f w).Valid ∧ (L w ↔ MALDec (f w))

/-- Open problem (Carnevale, D'Angelo and Olsen, Section 7): Minimum Aged Labeling with the age
`a` strictly between the diameter `D` and `2 * D + 2` is solvable in polynomial time or is
NP-hard. -/
theorem main : InP ∨ NPHard := by
  sorry

end OMA.S_minimum_aged_labeling_diameter_gap_complexity

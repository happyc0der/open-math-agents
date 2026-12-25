import Mathlib

/-!
# Is the optimal randomized Canadian Traveller ratio k + o(k)?

Source: https://doi.org/10.1016/j.ipl.2007.10.004
Credit: @happyc0der

## The question (community proposal, problem page text)

Let k ≥ 1 be an integer. A traveller knows a finite undirected multigraph G with positive rational edge lengths,
distinct vertices s, t joined by a path, and the bound k. An adversary fixes a hidden set F of at most k closed edges,
leaving a path from s to t, before the traveller draws any private randomness.

At each visited vertex, including s at the start, the traveller learns which incident edges are closed, for free. The
traveller may traverse any incident open edge, paying its length, and may retrace edges. A randomized strategy A may
use the public input, the entire observation and travel history and private randomness. There is no computation time
restriction.

Write D_F for the shortest distance from s to t in G - F and L_A(F) for total length walked until first reaching t,
with value +∞ on nonarrival. Define R(k) = sup over (G, s, t) of inf over A of max over F of E[L_A(F)] / D_F, where F
ranges over the feasible sets above and expectation is only over the traveller's private randomness.

Does R(k)/k tend to 1 as k → ∞? Equivalently, for every ε > 0, does there exist k_0 such that for every k ≥ k_0 and
every such map and pair of terminals, a single strategy achieves expected length at most (1 + ε) k D_F for every
feasible F?

Known (problem page): R(k) ≥ k + 1 (Westphal 2008, the source above) and R(k) ≤ (1 + 1/√2) k + √2 (Demaine, Huang,
Liao, Sadakane 2021). The problem page also cites unrefereed AI-written preprints (December 2026) claiming
R(k) ≤ 1.632943 k + 1.154825 for k ≥ 2 and R(k) ≥ k + 1 + (k + 1)^(1/3)/1000 for k + 1 ≥ 64000. The leading
coefficient 1 is open.

## What `main` asserts

`main` asserts the positive answer: `R k / k → 1` as `k → ∞`, in `ℝ≥0∞`, with `R` defined below exactly as on the
problem page. A disproof of `main` answers the question negatively.

Remark on the equivalent form. Westphal's bound R(k) ≥ k + 1 gives liminf R(k)/k ≥ 1, so `main` holds iff for every
ε > 0 eventually R(k) ≤ (1 + ε) k, which is the problem page's equivalent form (a strategy with ratio below
(1 + ε) k exists for each map once the infimum is below it). The deterministic reposition strategy (ratio 2k + 1)
shows R(k) < ⊤, so the value ⊤ plays no role.

## Modelling choices

* Map. An `Inst` has vertices `Fin n`, edges `Fin m`, an endpoint map `ends` (edge `e` joins `(ends e).1` and
  `(ends e).2` and may be traversed in either direction: undirected; parallel edges allowed: multigraph), rational
  lengths `len` and terminals `s`, `t`. `Inst.Valid`: all lengths positive, `s ≠ t`, and some walk joins `s` to `t`.
  Every finite multigraph has this form. Loops are not excluded; they change nothing (traversing a loop never helps
  the traveller, closing one never helps the adversary).
* Walks. A history is the list `h` of edges traversed so far, starting at `s`; `pos h` is the current vertex (each
  edge leads from the current vertex to its other endpoint). `Legal F h e`: `e` is incident to `pos h` and not
  closed. Walks may repeat edges and vertices (retracing allowed).
* Feasible sets and `D_F`. `Feasible k F`: at most `k` closed edges and some walk from `s` to `t` avoiding `F`.
  `shortestDist F` is the infimum of the lengths of such walks, in `ℝ≥0∞`; for a feasible `F` it is the shortest
  distance in `G - F` (a minimum, attained by a path), finite and positive.
* Information. `seen h` is the set of edges incident to a vertex visited along `h` (including `s` at the start);
  the traveller observes `obs F h`, the closed edges among them. A strategy is applied to `(h, obs F h)` only, so it
  never depends on closures it has not seen. Earlier observations are recoverable from `obs F h` (since `seen` only
  grows along `h`), so this is exactly the entire observation and travel history.
* Randomized strategies. `Strategy` is a behavioural strategy: for each history and observation a probability
  distribution (`PMF`) over the next edge, with fresh private randomness at each step. The traveller has perfect
  recall, so by Kuhn's theorem (Aumann's version for infinite plays) behavioural strategies induce the same
  distributions over plays as mixed strategies (a random choice of a deterministic strategy made before the walk),
  and the expected length depends only on that distribution. The strategy is chosen after the instance and `k` (the
  public input); `F` is fixed before the coins and the expectation is taken for each fixed `F` (oblivious
  adversary). No computability restriction.
* Illegal moves. The source only allows traversing an incident open edge. Instead of restricting the strategy type,
  a step naming an edge that is not incident to the current vertex, or is closed, costs `⊤`. A strategy doing this
  with positive probability at a reachable history has expected length `⊤` for that `F`, so such strategies never
  lower the infimum, while strategies that only make legal moves are charged exactly as in the source. Hence the
  infimum over `Strategy` equals the infimum over legal randomized strategies.
* Expected length. `prob σ F h` is the probability that the first moves are exactly `h`: all of them legal and `t`
  not reached before the last one (the traveller stops at its first arrival at `t`). `expLen σ F` sums, over all
  finite histories, this probability times the expected cost of the next step (zero once `t` is reached). By
  Tonelli this is the expectation of the total length walked until first reaching `t`. On nonarrival that total is
  `+∞`: every legal step costs at least the least edge length, which is positive, so a positive probability of
  never arriving makes `expLen` equal to `⊤`, as the source's convention requires.
* `R k` is the supremum over valid instances of the infimum over strategies of the maximum over feasible `F` of
  `expLen σ F / shortestDist F`, in `ℝ≥0∞` (finitely many `F`, so the supremum over `F` is a maximum).
-/

namespace OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109

open Filter Topology ENNReal

/-- A finite undirected multigraph with vertex set `Fin n`, edge set `Fin m` (edge `e` joins `(ends e).1` and
`(ends e).2`), rational edge lengths `len`, source `s` and target `t`. -/
structure Inst where
  n : ℕ
  m : ℕ
  ends : Fin m → Fin n × Fin n
  len : Fin m → ℚ
  s : Fin n
  t : Fin n

namespace Inst

variable (I : Inst)

/-- Edge `e` is incident to vertex `v`. -/
def Incident (e : Fin I.m) (v : Fin I.n) : Prop :=
  (I.ends e).1 = v ∨ (I.ends e).2 = v

instance (e : Fin I.m) (v : Fin I.n) : Decidable (I.Incident e v) := by
  unfold Incident; infer_instance

/-- The vertex reached by traversing edge `e` from vertex `v` (its other endpoint, for `e` incident to `v`). -/
def cross (v : Fin I.n) (e : Fin I.m) : Fin I.n :=
  if (I.ends e).1 = v then (I.ends e).2 else (I.ends e).1

/-- The current vertex after traversing the edges of `h` in order, starting from `s`. -/
def pos (h : List (Fin I.m)) : Fin I.n :=
  h.foldl I.cross I.s

/-- After history `h`, traversing `e` is allowed: `e` is incident to the current vertex and not closed. -/
def Legal (F : Finset (Fin I.m)) (h : List (Fin I.m)) (e : Fin I.m) : Prop :=
  I.Incident e (I.pos h) ∧ e ∉ F

/-- `h` is a walk from `s` in `G - F`. -/
def IsWalk (F : Finset (Fin I.m)) (h : List (Fin I.m)) : Prop :=
  ∀ i (hi : i < h.length), I.Legal F (h.take i) h[i]

/-- `F` is a feasible set of closed edges for the bound `k`: at most `k` edges, `s` and `t` still joined. -/
def Feasible (k : ℕ) (F : Finset (Fin I.m)) : Prop :=
  F.card ≤ k ∧ ∃ h, I.IsWalk F h ∧ I.pos h = I.t

/-- The instance is admissible: positive lengths, `s ≠ t`, and `s`, `t` joined by a walk in `G`. -/
def Valid : Prop :=
  (∀ e, 0 < I.len e) ∧ I.s ≠ I.t ∧ ∃ h, I.IsWalk ∅ h ∧ I.pos h = I.t

/-- Total length of a list of edges. -/
noncomputable def walkLen (h : List (Fin I.m)) : ℝ≥0∞ :=
  (h.map fun e => ENNReal.ofReal (I.len e)).sum

/-- `D_F`: the shortest distance from `s` to `t` in `G - F` (`⊤` if they are not joined). -/
noncomputable def shortestDist (F : Finset (Fin I.m)) : ℝ≥0∞ :=
  ⨅ (h : List (Fin I.m)) (_ : I.IsWalk F h ∧ I.pos h = I.t), I.walkLen h

/-- The vertices visited along `h`, including `s`. -/
def visited (h : List (Fin I.m)) : Finset (Fin I.n) :=
  (Finset.range (h.length + 1)).image fun i => I.pos (h.take i)

/-- The edges incident to some visited vertex: those whose status the traveller has seen. -/
def seen (h : List (Fin I.m)) : Finset (Fin I.m) :=
  Finset.univ.filter fun e => ∃ v ∈ I.visited h, I.Incident e v

/-- The traveller's observation after history `h`: the closed edges among the edges it has seen. -/
def obs (F : Finset (Fin I.m)) (h : List (Fin I.m)) : Finset (Fin I.m) :=
  F ∩ I.seen h

/-- A randomized (behavioural) strategy: given the history and the observation, a distribution on the next edge. -/
abbrev Strategy : Type := List (Fin I.m) → Finset (Fin I.m) → PMF (Fin I.m)

/-- Every move of `h` is legal and is made before the traveller has reached `t`. -/
def Ongoing (F : Finset (Fin I.m)) (h : List (Fin I.m)) : Prop :=
  ∀ i (hi : i < h.length), I.pos (h.take i) ≠ I.t ∧ I.Legal F (h.take i) h[i]

open Classical in
/-- The probability, under strategy `σ` against closed set `F`, that the traveller's first moves are exactly `h`. -/
noncomputable def prob (σ : I.Strategy) (F : Finset (Fin I.m)) (h : List (Fin I.m)) : ℝ≥0∞ :=
  if I.Ongoing F h then ∏ i : Fin h.length, σ (h.take i) (I.obs F (h.take i)) (h.get i) else 0

open Classical in
/-- The cost of choosing edge `e` after history `h`: its length if the move is legal, `⊤` otherwise. -/
noncomputable def cost (F : Finset (Fin I.m)) (h : List (Fin I.m)) (e : Fin I.m) : ℝ≥0∞ :=
  if I.Legal F h e then ENNReal.ofReal (I.len e) else ⊤

open Classical in
/-- `E[L_σ(F)]`: the expected total length walked until first reaching `t` (`⊤` if arrival fails with positive
probability, or if an illegal move is made with positive probability). -/
noncomputable def expLen (σ : I.Strategy) (F : Finset (Fin I.m)) : ℝ≥0∞ :=
  ∑' h : List (Fin I.m), I.prob σ F h *
    (if I.pos h = I.t then 0 else ∑ e, σ h (I.obs F h) e * I.cost F h e)

end Inst

/-- `R(k)`: the supremum over maps and terminals of the infimum over randomized strategies of the maximum over
feasible closed sets `F` of `E[L_A(F)] / D_F`. -/
noncomputable def R (k : ℕ) : ℝ≥0∞ :=
  ⨆ (I : Inst) (_ : I.Valid), ⨅ (σ : I.Strategy),
    ⨆ (F : Finset (Fin I.m)) (_ : I.Feasible k F), I.expLen σ F / I.shortestDist F

/-- The optimal randomized Canadian Traveller ratio is `k + o(k)`: `R(k)/k → 1` as `k → ∞`. -/
theorem main : Tendsto (fun k : ℕ => R k / (k : ℝ≥0∞)) atTop (𝓝 1) := by
  sorry

end OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109

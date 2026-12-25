import Mathlib

/-!
# Fixed-parameter tractability of Boolean Attribute Model recognition parameterized by number of voters

Source: https://arxiv.org/abs/2511.13445
Credit: @happyc0der

Reference: C. Anzinger, J. Chen, C. Hatschka, M. Sorge, A. Temper, How Hard is it to Explain
Preferences Using Few Boolean Attributes?, arXiv:2511.13445 (AAAI 2026), Table 1 (the entry ? for
BAM and parameter n), Section 3 (after Corollary 1) and Section 6; community proposal by @rpinho.

Question, as the problem states it: Does there exist a computable function f : ℕ → ℕ (with
ℕ = {1, 2, …}), a constant c ≥ 1, and a deterministic algorithm that, given any integers m ≥ 1 and
n ≥ 1, any explicit preference profile P = (C, V, R) over C = {1, …, m} and V = {1, …, n}, and any
integer k with 0 ≤ k ≤ m(m − 1), decides whether P admits a k-Boolean attribute model in time at
most f(n) · (|P| + k)^c? Alternatively, establish W[1]-hardness with parameter n or prove
NP-hardness for a fixed number of voters.

Definitions, as the source gives them: each voter v ranks a subset C_v of C by a strict linear
order ≻_v, given explicitly as an ordered list of the |C_v| distinct elements of C_v; alternatives
outside C_v are unranked by v. |P| = m + n + ∑_v |C_v|. For [k] = {1, …, k} ([0] = ∅), a k-Boolean
attribute model (k-BAM) is a pair has : C → 2^[k], cares : V → 2^[k] such that for every voter v
and all c, d ∈ C_v with c ≻_v d, score_v(c) > score_v(d), where score_v(c) = |has(c) ∩ cares(v)|.
(A 0-BAM exists iff |C_v| ≤ 1 for all v; a k-BAM always exists once
k ≥ min{m(m − 1), n(m − 1)}, Lemma 3.)

Modelling choices:
* An input `x : BAMInput` is the number `m` of alternatives, the bound `k` and the list `prefs` of
  rankings: voter `v` is position `v` of `prefs` (so `n = prefs.length`, and two voters may submit
  the same ranking), and `prefs[v]` lists the alternatives of C_v best first. Alternatives are
  `0, …, m − 1`, voters `0, …, n − 1` and attributes `Fin k`, a relabelling of {1, …, m},
  {1, …, n} and [k]. `Valid x` is the source's input condition: `m ≥ 1`, `n ≥ 1`,
  `k ≤ m(m − 1)`, and every list has no repeated entry and only entries below `m` (empty lists,
  i.e. C_v = ∅, are allowed).
* `HasBAM x` says that some `has, cares : ℕ → Finset (Fin k)` make the score strictly decrease
  along every list: for positions `i < j` of `prefs[v]`, the alternative at `j` scores less than the
  one at `i`. Since the list is the strict order ≻_v (earlier means preferred), this is exactly
  c ≻_v d → score_v(c) > score_v(d). The maps are defined on all of ℕ, but only their values at
  ranked alternatives (all below `m`) and at voters `v < n` enter, so this is the same as maps
  C → 2^[k] and V → 2^[k]. A model with fewer than `k` attributes is a `k`-BAM with unused
  attributes, so attribute set `Fin k` also covers at most `k` attributes.
* `size x` is |P| = m + n + ∑_v |C_v|, and the step bound is `f n · (|P| + k)^c` as in the source.
* The input is the bit string `encode x`: `m` and `k` in unary, then for every voter the length of
  its list in unary followed by its alternatives, each in binary of the fixed width `m` (least
  significant bit first). It is lossless on valid inputs, and its length L satisfies
  |P| + k ≤ L ≤ (|P| + k + 2)(m + 2), so it is polynomially equivalent to the explicit profile.
* The algorithm is a Mathlib `FinTM2` (finitely many stacks, labels and states) with every stack
  alphabet finite, run with `TM2OutputsInTime`: from the encoded input on the input stack it halts
  with the output `[b]` on the output stack within the step bound. It is deterministic, and a step
  of such a multi-stack machine is a constant number of elementary stack operations, so this is
  the usual notion of running time up to constant factors. `f : ℕ → ℕ` is `Computable`; the
  source's f maps positive integers to positive integers, and since `n ≥ 1` and `max f 1` is
  computable whenever `f` is, the two readings agree.

`main` states the positive answer (BAM is fixed-parameter tractable in the number n of voters),
the direction the authors weakly conjecture. A disproof of `main` (no such f, c and machine exist)
answers the question negatively, unconditionally. The source's alternative answers, W[1]-hardness
for n or NP-hardness for a fixed n, rule out fixed-parameter tractability only under FPT ≠ W[1]
resp. P ≠ NP, so on their own they neither prove nor disprove `main`.

Status: open. Known: n = 1 is trivial (a k-BAM exists iff |C_1| ≤ k + 1, as the proposal notes).
From the same paper: n = 2 is solvable in linear time (Theorem 4);
BAM is FPT in m (Theorem 3) and in n + k (Corollary 1), linear-time for k ≤ 2 (Theorem 2) and
NP-complete for every fixed k ≥ 3 (Theorem 1). The authors report unsuccessful attempts at
W[1]-hardness for n.
-/

namespace OMA.S_boolean_attribute_model_voter_fpt

open Turing

/-- An input of BAM: `m` alternatives `0, …, m − 1`, the number `k` of attributes, and one ranking
per voter (voter `v` is position `v` of `prefs`), each listing alternatives best first. -/
structure BAMInput where
  /-- the number of alternatives -/
  m : ℕ
  /-- the number of attributes -/
  k : ℕ
  /-- the rankings, one per voter, each best first -/
  prefs : List (List ℕ)

/-- The source's input condition: `m ≥ 1`, `n ≥ 1`, `0 ≤ k ≤ m(m − 1)`, and each ranking is a list
of distinct alternatives below `m`. -/
def Valid (x : BAMInput) : Prop :=
  1 ≤ x.m ∧ 1 ≤ x.prefs.length ∧ x.k ≤ x.m * (x.m - 1) ∧
    ∀ l ∈ x.prefs, l.Nodup ∧ ∀ a ∈ l, a < x.m

/-- The score of alternative `c` for voter `v`: `|has(c) ∩ cares(v)|`. -/
def score {k : ℕ} (has cares : ℕ → Finset (Fin k)) (v c : ℕ) : ℕ :=
  (has c ∩ cares v).card

/-- The input admits a `k`-Boolean attribute model: along every voter's ranking the score
strictly decreases (an alternative at position `i` scores more than any at a later position `j`). -/
def HasBAM (x : BAMInput) : Prop :=
  ∃ has cares : ℕ → Finset (Fin x.k),
    ∀ v (hv : v < x.prefs.length) (i j : ℕ) (hij : i < j) (hj : j < x.prefs[v].length),
      score has cares v x.prefs[v][j] < score has cares v x.prefs[v][i]

/-- The representation size `|P| = m + n + ∑_v |C_v|`. -/
def size (x : BAMInput) : ℕ :=
  x.m + x.prefs.length + (x.prefs.map List.length).sum

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- `j` in unary: `j` ones, then a zero. -/
def unary (j : ℕ) : List Bool := List.replicate j true ++ [false]

/-- The bit encoding of an input: `m` and `k` in unary, then each ranking as its length in unary
followed by its alternatives, each in `m` bits. -/
def encode (x : BAMInput) : List Bool :=
  unary x.m ++ unary x.k ++
    (x.prefs.map fun l => unary l.length ++ (l.map (bitsOfNat x.m)).flatten).flatten

/-- The machine, started on the encoded input, halts with output `[b]` within `t` steps. -/
def AnswersIn (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (x : BAMInput)
    (t : ℕ) (b : Bool) : Prop :=
  Nonempty (TM2OutputsInTime M ((encode x).map e.invFun) (some ([b].map e'.invFun)) t)

/-- BAM is fixed-parameter tractable in the number of voters: a computable `f`, a constant
`c ≥ 1` and one deterministic machine deciding every valid input within `f(n) · (|P| + k)^c`
steps. -/
theorem main :
    ∃ (f : ℕ → ℕ) (c : ℕ) (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool),
      Computable f ∧ 1 ≤ c ∧ (∀ i, Finite (M.Γ i)) ∧
      ∀ x : BAMInput, Valid x →
        ∃ b : Bool, AnswersIn M e e' x (f x.prefs.length * (size x + x.k) ^ c) b ∧
          (b = true ↔ HasBAM x) := by
  sorry

end OMA.S_boolean_attribute_model_voter_fpt

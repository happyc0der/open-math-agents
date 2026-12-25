import Mathlib

/-!
# Amortized cell-probe complexity of deterministic linear-space dynamic membership

Source: https://arxiv.org/abs/2612.29784 (Y. Hu, J. Kuszmaul, W. Kuszmaul, J. Liang, Nearly Tight
Bounds for Deterministic Dynamic Dictionaries, v1, 17 Dec 2026; cited below as HKKL) for the model and
the known bounds. The question of the true order was raised by S. Yingchareonthawornchai and
G. Zuzic (https://arxiv.org/abs/2612.15100, Section 7; cited below as YZ).
Problem: https://lefttosolve.com/p/deterministic-linear-space-dynamic-membership-exponent
Credit: @happyc0der

The problem as posed: work in Yao's cell-probe model. For `N ≥ 2` let `w = 2⌈log₂ N⌉`; keys are
`w`-bit words. A deterministic dynamic membership structure for `N` keys uses `S` cells of `w` bits,
starts from a fixed initial memory, and supports `insert(x)` and `member(x)`; each operation is a
deterministic adaptive decision tree that reads and writes cells, and its cost is the number of cells
it accesses. It must answer every `member` query correctly on every sequence of at most `2N`
operations containing at most `N` distinct insertions. For a constant `C ≥ 1`, let `T_C(N)` be the
least `t` such that some such structure with `S ≤ CN` cells performs every such sequence with total
cost at most `t · N`. Is there a constant `C` with `T_C(N) = O(log log N)`?

What is known (HKKL): `T_C(N) = Ω(log log N)` for every fixed `C` (Theorem B.1, in an appendix the
authors call less thoroughly edited; Theorem 10.5 gives `Ω(log log N / log log log N)`), and for some
`C`, `T_C(N) ≤ (log log N)^(1+o(1))` (Theorem 8.1: worst-case time per operation on the word RAM,
which carries over to the cell-probe model). Whether the factor `(log log N)^o(1)` can be removed is
open.

`main` asserts the POSITIVE answer: there are `C ≥ 1` and `K` such that for all large `N` some
structure with at most `C · N` cells answers correctly on every legal sequence and has total cost at
most `K · N · log₂ log₂ N` on each of them. A disproof of `main` answers no: then
`T_C(N) / log log N` is unbounded for every fixed `C`.

Modelling choices:
* Words: a cell holds an element of `Fin (2 ^ w)` with `w = 2 * Nat.clog 2 N` (and `Nat.clog 2 N` is
  `⌈log₂ N⌉` for `N ≥ 1`). Keys are elements of the same type: the universe is `[2^w]`, as on the
  problem page and in HKKL Theorem B.1 (which allows `[N^2]` or `[2^w]`).
* Operations: a decision tree (`Prog`) either stops with an answer, or reads a cell and branches on
  its full content, or writes a fixed value into a cell and continues. Each key `x` has its own tree
  for `insert x` (answer `Unit`) and its own tree for `member x` (answer `Bool`). The trees, the
  initial memory and `S` may depend arbitrarily on `N` (the model is non-uniform), computation
  between probes is free, and nothing but the memory persists between operations; member trees may
  write. This is the model of HKKL Section 10 and YZ Section 2.1. The trees are finite, since a well
  founded tree with finite branching is finite.
* Cost: the number of probes, i.e. of read and write nodes on the path followed, summed over the
  sequence. Both papers count probes (HKKL: the cost of an operation is its number of probes (reads
  and writes); YZ: the inner nodes on the path are the probes). Reading the number of cells it
  accesses as the number of distinct cells touched changes nothing: distinct cells never exceed
  probes, and a tree can be normalised to keep a private copy of every cell it has touched, read
  each cell at most once and write each modified cell once at the end, with the same answers and
  final memories and at most twice as many probes as distinct cells.
* Legal sequences: at most `2N` operations, no key inserted twice, at most `N` insertions, run from
  the initial memory (which represents the empty set). This is the convention of both papers (HKKL:
  a sequence is legal if it never inserts a key that is already present, with at most `n`
  insertions; YZ: no key is inserted twice and at most `N` keys are inserted), and it is how at most
  `N` distinct insertions is read here. The other reading (repeated insertions allowed, at most `N`
  distinct keys inserted) gives the same answer: such a structure is in particular one of ours, and
  conversely a structure of ours for capacity `2N` handles it if `insert x` is replaced by
  `member x` followed, when the answer is false, by `insert x` (this feeds it at most
  `4N = 2 · (2N)` operations, no key twice, at most `N` insertions), with each of its cells of
  `w(2N) = w(N) + 2` bits stored in two cells of `w(N)` bits; space and cost grow by constant
  factors.
* Correctness: every `member x` answers `true` iff `x` was inserted earlier in the sequence.
* `T_C(N) = O(log log N)` is written as: some `K` such that for all large `N` some structure with
  `S ≤ C · N` cells has total cost at most `K · N · log₂ log₂ N` on every legal sequence. The least
  `t` in the definition of `T_C(N)` is attained (the costs are natural numbers), so this is the same
  condition. `C` ranges over natural numbers with `C ≥ 1`; this loses nothing, since only the
  existence of some `C` is asked and a larger `C` allows more structures.
-/

namespace OMA.S_deterministic_linear_space_dynamic_membership_exponent

/-- The word length `w = 2 * ⌈log₂ N⌉`. -/
def wordLen (N : ℕ) : ℕ := 2 * Nat.clog 2 N

/-- A `w`-bit word, `w = wordLen N`: the content of a cell, and also a key. -/
abbrev Word (N : ℕ) : Type := Fin (2 ^ wordLen N)

/-- An adaptive cell-probe decision tree over `S` cells whose contents lie in `Fin W`, with answers
in `α`: stop with an answer, or read cell `s` and continue with the subtree chosen by its content,
or write the value `v` into cell `s` and continue. -/
inductive Prog (S W : ℕ) (α : Type) : Type
  | ret (a : α) : Prog S W α
  | read (s : Fin S) (next : Fin W → Prog S W α) : Prog S W α
  | write (s : Fin S) (v : Fin W) (next : Prog S W α) : Prog S W α

/-- Running a tree on memory `M`: the answer, the final memory, and the number of probes (read and
write nodes on the path followed). -/
def Prog.run {S W : ℕ} {α : Type} : Prog S W α → (Fin S → Fin W) → α × (Fin S → Fin W) × ℕ
  | .ret a, M => (a, M, 0)
  | .read s next, M =>
      let r := (next (M s)).run M
      (r.1, r.2.1, r.2.2 + 1)
  | .write s v next, M =>
      let r := next.run (Function.update M s v)
      (r.1, r.2.1, r.2.2 + 1)

/-- A deterministic dynamic membership structure for capacity `N` with `S` cells of `wordLen N`
bits: a fixed initial memory and, for every key, a decision tree for `insert` and one for
`member`. -/
structure DS (N S : ℕ) where
  /-- the fixed initial memory -/
  init : Fin S → Word N
  /-- the decision tree of `insert x` -/
  ins : Word N → Prog S (2 ^ wordLen N) Unit
  /-- the decision tree of `member x` -/
  mem : Word N → Prog S (2 ^ wordLen N) Bool

/-- An operation: `insert x` or `member x`. -/
inductive Op (N : ℕ) : Type
  | ins (x : Word N) : Op N
  | mem (x : Word N) : Op N

/-- The keys inserted by a sequence of operations, in order, with repetitions. -/
def insertedKeys {N : ℕ} : List (Op N) → List (Word N)
  | [] => []
  | .ins x :: ops => x :: insertedKeys ops
  | .mem _ :: ops => insertedKeys ops

/-- Legal sequences for capacity `N`: at most `2N` operations, no key inserted twice, and at most
`N` insertions. -/
def Legal (N : ℕ) (ops : List (Op N)) : Prop :=
  ops.length ≤ 2 * N ∧ (insertedKeys ops).Nodup ∧ (insertedKeys ops).length ≤ N

/-- Executing a sequence of operations from memory `M`: the answers to its `member` queries, in
order, and the total number of probes. -/
def exec {N S : ℕ} (D : DS N S) : List (Op N) → (Fin S → Word N) → List Bool × ℕ
  | [], _ => ([], 0)
  | .ins x :: ops, M =>
      let r := (D.ins x).run M
      let e := exec D ops r.2.1
      (e.1, r.2.2 + e.2)
  | .mem x :: ops, M =>
      let r := (D.mem x).run M
      let e := exec D ops r.2.1
      (r.1 :: e.1, r.2.2 + e.2)

/-- The correct answers to the `member` queries of a sequence, in order, when the keys in `X` were
inserted before it. -/
def answers {N : ℕ} : List (Op N) → Finset (Word N) → List Bool
  | [], _ => []
  | .ins x :: ops, X => answers ops (insert x X)
  | .mem x :: ops, X => decide (x ∈ X) :: answers ops X

/-- `D` answers every `member` query of `ops` correctly, starting from its initial memory (the
empty set). -/
def Correct {N S : ℕ} (D : DS N S) (ops : List (Op N)) : Prop :=
  (exec D ops D.init).1 = answers ops ∅

/-- The total number of probes `D` makes on `ops`, starting from its initial memory. -/
def totalCost {N S : ℕ} (D : DS N S) (ops : List (Op N)) : ℕ :=
  (exec D ops D.init).2

/-- Positive answer: for some constant `C ≥ 1`, `T_C(N) = O(log log N)`. That is, there are `C`
and `K` such that for all large `N` some structure with at most `C · N` cells answers correctly on
every legal sequence and makes at most `K · N · log₂ log₂ N` probes on each of them. (A disproof
answers the question negatively.) -/
theorem main :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ K : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      ∃ S : ℕ, S ≤ C * N ∧ ∃ D : DS N S, ∀ ops : List (Op N), Legal N ops →
        Correct D ops ∧ (totalCost D ops : ℝ) ≤ K * N * Real.logb 2 (Real.logb 2 N) := by
  sorry

end OMA.S_deterministic_linear_space_dynamic_membership_exponent

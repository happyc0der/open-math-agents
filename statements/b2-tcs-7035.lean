import Mathlib

/-!
# Single-exponential Directed Feedback Vertex Set

Source: https://arxiv.org/abs/2612.23251 (D. Lokshtanov, M. S. Ramanujan, S. Saurabh, When Recursion
is Better than Permutation: Breaking the Factorial Barrier for Directed Feedback Vertex Set, 2026)
and TCS500 card TCS-7035 (https://vaclavrozhon.github.io/TCS500/, file catalog.csv), whose formal
question is the problem text and whose definitions fix the conventions used below.
Problem: https://lefttosolve.com/cs/p/b2-tcs-7035
Credit: @happyc0der

The question (TCS500 card TCS-7035, as on the problem page): Do there exist a uniform deterministic
algorithm and constants `A, c > 0`, `d ∈ ℕ`, which decide Directed Feedback Vertex Set on every
`n`-vertex directed graph and deletion budget `0 ≤ k ≤ n` within `A 2^(c k) (n+1)^d`
bit-computation steps? The answer must be YES exactly when deleting at most `k` vertices makes the
graph acyclic. The exponential dependence is solely on the solution-size budget, and the
polynomial exponent is independent of `k`.

Status: open. The source gives a `2^(O(k (1 + log* k))) (n + m)` time algorithm (Theorem 1) and
says that whether the `log* k` factor can be removed, to reach `2^(O(k)) n^(O(1))` time, remains
open; the earlier bounds carried a `k!` factor (`4^k k! n^(O(1))`, Chen, Liu, Lu, O'Sullivan and
Razgon 2008).

Conventions (the card's definitions, item by item):
* Digraph: `D = ([n], E)` with `n ≥ 1` and `E ⊆ [n] × [n]`; self-loops and opposite arcs are
  allowed, repeated arcs are not represented. Here the vertices are `Fin n = {0, …, n-1}` and `D`
  is its adjacency matrix `e : Fin n → Fin n → Bool`, with `e i j = true` iff `(i, j) ∈ E`, the
  arc from `i` to `j`.
* Directed cycle: distinct vertices `v_1, …, v_t`, `t ≥ 1`, with arcs `(v_j, v_(j+1))` for `j < t`
  and `(v_t, v_1)`; so a self-loop is a cycle of length one and two opposite arcs a cycle of
  length two. In `HasCycleOutside` the vertices are numbered `v 0, …, v t` instead, so there are
  `t + 1 ≥ 1` of them.
* For `S ⊆ [n]` the remaining graph is the induced digraph on `[n] \ S`; its directed cycles are
  exactly the directed cycles of `D` with no vertex in `S` (`HasCycleOutside e S`). A feedback
  vertex set is an `S` for which there is none; its cost is `|S|` (no weights). `HasDFVS e k`
  says some feedback vertex set has at most `k` vertices: the YES answer for `(D, k)`.
* Machine: the card asks for a deterministic multitape Turing machine with one finite program for
  all `n, k, D`, no advice and no random bits, each transition costing one step. Here algorithms
  are Mathlib's `Turing.TM2ComputableAux Bool Bool` machines (finitely many stacks, program
  labels and internal states) with every stack alphabet finite, and the running time is the
  number of `step`s in `Turing.TM2OutputsInTime`: started on the input word, the machine halts
  within `t` steps with exactly the one-bit verdict on its output stack (as Mathlib's `haltList`
  requires, its other stacks are then empty and its internal state is the initial one; clearing
  them costs at most linear extra time). One TM2 step executes
  one statement of the finite program, so a bounded number of stack operations; multitape Turing
  machines and multi-stack machines simulate each other with linear time overhead, and the class
  of bounds `A 2^(c k) (n+1)^d` is closed under such overheads (even under polynomial ones:
  cubing gives `A^3 2^(3 c k) (n+1)^(3 d)`, and an additive polynomial in `n` is absorbed since
  `2^(c k) ≥ 1`), so this choice of model does not change the answer.
* Input word, exactly as on the card: `1^n 0`, then the `n^2` adjacency bits in row-major order
  (row `i` lists `e i 0, …, e i (n-1)`), then exactly `ℓ = ⌈log₂ (n+1)⌉` bits (`Nat.clog 2 (n+1)`)
  giving `k ∈ {0, …, n}` in binary, most significant bit first (`kBits`). Only valid inputs
  (`n ≥ 1`, `k ≤ n`) are constrained; the card puts no condition on malformed strings.
* `A` and `c` are positive reals and `d` a natural number; they and the machine are chosen before
  `n`, `D` and `k`. The bound is real-valued: `t ≤ A * 2 ^ (c * k) * (n + 1) ^ d`.
* `main` states that the answer is YES: such a machine and constants exist. A proof of its
  negation answers NO.
-/

namespace OMA.S_b2_tcs_7035

/-- `e` has a directed cycle none of whose vertices lies in `S`: distinct vertices
`v 0, v 1, …, v t` (there are `t + 1 ≥ 1` of them), all outside `S`, with an arc from `v j` to
`v (j + 1)` for every `j < t` and an arc from `v t` back to `v 0`. For `t = 0` this is a
self-loop, for `t = 1` a pair of opposite arcs. -/
def HasCycleOutside {n : ℕ} (e : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∃ (t : ℕ) (v : Fin (t + 1) → Fin n), Function.Injective v ∧ (∀ j, v j ∉ S) ∧
    (∀ j : Fin t, e (v j.castSucc) (v j.succ) = true) ∧ e (v (Fin.last t)) (v 0) = true

/-- `S` is a directed feedback vertex set of `e`: deleting `S` leaves no directed cycle. -/
def IsFeedbackVertexSet {n : ℕ} (e : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ¬ HasCycleOutside e S

/-- `(e, k)` is a YES instance of Directed Feedback Vertex Set: deleting at most `k` vertices
makes the digraph acyclic. -/
def HasDFVS {n : ℕ} (e : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ IsFeedbackVertexSet e S

/-- The budget `k` as exactly `⌈log₂ (n+1)⌉` bits, most significant bit first: the bits of `k` at
positions `ℓ - 1, …, 1, 0` where `ℓ = Nat.clog 2 (n + 1)`. For `k ≤ n` this is the binary
representation of `k` padded with leading zeros to length `ℓ`. -/
def kBits (n k : ℕ) : List Bool :=
  (List.range (Nat.clog 2 (n + 1))).reverse.map k.testBit

/-- The input word of `(D, k)`: `1^n 0`, the adjacency matrix in row-major order, then `kBits`. -/
def encode {n : ℕ} (e : Fin n → Fin n → Bool) (k : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => e i j) ++ kBits n k

/-- Directed Feedback Vertex Set has a single-exponential algorithm: one machine decides every
instance `(D, k)` with `1 ≤ n` and `k ≤ n` within `A * 2 ^ (c * k) * (n + 1) ^ d` steps. (A proof
of the negation answers the question too.) -/
theorem main : ∃ (M : Turing.TM2ComputableAux Bool Bool) (A c : ℝ) (d : ℕ),
    0 < A ∧ 0 < c ∧ (∀ s, Finite (M.tm.Γ s)) ∧
    ∀ (n : ℕ) (e : Fin n → Fin n → Bool) (k : ℕ), 1 ≤ n → k ≤ n →
      ∃ v : Bool, (v = true ↔ HasDFVS e k) ∧
        ∃ t : ℕ, (t : ℝ) ≤ A * (2 : ℝ) ^ (c * k) * ((n : ℝ) + 1) ^ d ∧
          Nonempty (Turing.TM2OutputsInTime M.tm ((encode e k).map M.inputAlphabet.invFun)
            (some ([v].map M.outputAlphabet.invFun)) t) := by
  sorry

end OMA.S_b2_tcs_7035

import Mathlib

/-!
# FPT versus W[1]

Source: the TCS500 benchmark of Michal Koucký and Václav Rozhoň, problem TCS-6592,
https://vaclavrozhon.github.io/TCS500/ (the problem page also cites
https://raw.githubusercontent.com/openai/math/main/CONTENTS.md).
Credit: @happyc0der

The question (TCS-6592): does there exist one deterministic algorithm A, a total computable
function f : ℕ → ℕ≥1 and an integer c ≥ 0 such that A decides whether G contains a k-clique and
uses at most f(k)(N+2)^c steps for every encoded pair (G,k) of total bit length N? The exponent c
is independent of both k and G. Equivalently, is FPT = W[1] under parameterized many-one
reductions?

`main` asserts the affirmative answer: k-Clique, parameterized by k, is fixed-parameter
tractable, which (Clique being W[1]-complete) is FPT = W[1]. The conjectured answer is no:
`¬ main` is FPT ≠ W[1], so a proof of the negation of `main` answers the question negatively.
P = NP would give `main` (with f = 1), so a proof of `¬ main` would also prove P ≠ NP.

Conventions of the source, all kept:
* A graph is finite, simple and undirected on the vertex set {1, …, n}, n = 0 included; here a
  `SimpleGraph (Fin n)`, vertex i of `Fin n` standing for vertex i + 1.
* A k-clique is a set of exactly k pairwise adjacent vertices (`SimpleGraph.IsNClique`). The
  empty set is a 0-clique, and there is no k-clique when k > n.
* The pair (G, k) is encoded as 1^n 0, then the n × n adjacency matrix in row order, then the
  ordinary binary representation of k (most significant bit first; 0 is written as 0, otherwise
  there is no leading zero), with 1 read as `true` and 0 as `false`. N is the total length,
  the bits of k included. The valid strings are exactly these encodings (a unary header, a
  symmetric zero-diagonal matrix, and the canonical binary of k as the entire remaining suffix).
  Every other bit string is malformed, and A must reject it within a fixed polynomial of its
  length, as the source requires.
* The bound f(k)(N+2)^c applies to every valid pair, k > n included. f is total computable
  (Mathlib's `Computable`) with f(k) ≥ 1 for every k, and c is a natural number. The same A, f
  and c serve every pair; the parameter is k alone, with no promise on the graph.

Machine model. The source fixes one deterministic multitape Turing machine with a finite program,
a read-only input tape and initially blank work tapes, its time counting every transition. Here A
is a Mathlib multi-stack machine (`Turing.FinTM2`, bundled with identifications of its input and
output stack alphabets with `Bool` as `Turing.TM2ComputableAux Bool Bool`): finitely many stacks,
labels and internal states, so only finitely many stack symbols can ever be pushed. It starts with
the input bits on its input stack and must halt with exactly the one answer bit on its output
stack (Mathlib's halting configuration also has every other stack empty and the internal state
reset). Time is the number of steps, through `Turing.TM2OutputsInTime`; each step executes one
statement of the fixed program, that is boundedly many stack operations. A tape is two stacks and
a stack is a tape, so the two models simulate each other with constant-factor overhead plus O(N)
steps to copy the input and to empty the stacks at the end. As f(k) ≥ 1 and (N+2)^c ≥ 1, these
overheads are absorbed into f and c (and into the polynomial for malformed strings), so the
question has the same answer in both models. The encoding, the malformed-input clause and the
bound are those of the TCS500 Lean statement Atlas500.GroupC.TCS6592, which uses the project's
own machine model.
-/

namespace OMA.S_b2_tcs_6592

/-- The ordinary binary representation of `k`, most significant bit first: the bits of `k` at
positions `log2 k, …, 1, 0`. For `k = 0` it is the single bit `false` (the digit 0); for `k > 0`
its first bit is `true`, so there is no leading zero. -/
def bin (k : ℕ) : List Bool :=
  (List.range (k.log2 + 1)).reverse.map k.testBit

/-- The adjacency matrix of `G` in row order: the bits `G.Adj i j` for `i = 0, …, n - 1` and,
within row `i`, for `j = 0, …, n - 1`. -/
noncomputable def adjBits {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun i => (List.finRange n).map fun j => decide (G.Adj i j)

/-- The encoding of the pair `(G, k)`: `1^n 0`, the adjacency matrix of `G` in row order, then
`k` in binary. Its length, `n + 1 + n * n + (log2 k + 1)`, is the source's `N`. -/
noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++ adjBits G ++ bin k

/-- A bit string is valid when it encodes some pair `(G, k)`, and malformed otherwise. -/
def Valid (x : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), x = encode G k

/-- `G` contains a `k`-clique: a set of exactly `k` pairwise adjacent vertices. -/
def HasClique {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), G.IsNClique k s

/-- Run on the input `x`, the machine `A` halts within `t` steps with the single bit `b` as its
output, where `b = true` exactly when `P` holds. -/
def AnswersWithin (A : Turing.TM2ComputableAux Bool Bool) (x : List Bool) (P : Prop) (t : ℕ) :
    Prop :=
  ∃ b : Bool, (b = true ↔ P) ∧
    Nonempty (Turing.TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm)
      (some [A.outputAlphabet.symm b]) t)

/-- `A` rejects every malformed string, outputting `false` within a fixed polynomial of the
string's length. -/
def RejectsMalformed (A : Turing.TM2ComputableAux Bool Bool) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x : List Bool, ¬ Valid x → AnswersWithin A x False (p.eval x.length)

/-- The affirmative answer to TCS-6592: one machine `A`, one computable `f ≥ 1` and one exponent
`c` such that `A` rejects malformed strings in polynomial time and, on the encoding of every pair
`(G, k)`, of length `N`, decides whether `G` contains a `k`-clique within `f k * (N + 2) ^ c`
steps. Its negation is FPT ≠ W[1]. -/
theorem main :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ) (c : ℕ),
      Computable f ∧ (∀ k, 1 ≤ f k) ∧ RejectsMalformed A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
        AnswersWithin A (encode G k) (HasClique G k) (f k * ((encode G k).length + 2) ^ c) := by
  sorry

end OMA.S_b2_tcs_6592

import Mathlib

/-!
# Superlinear circuit lower bound for a polynomial-time function

Source: Left to Solve problem superlinear-circuit-lower-bound (computer science). The problem
page cites ECCC TR26-260 (https://eccc.weizmann.ac.il/report/2026/260/) and the TCS500 catalogue
entry TCS-0015, Superlinear Boolean circuit lower bounds
(https://vaclavrozhon.github.io/TCS500/catalog.csv).
Credit: @happyc0der

The claim (problem page). Find one length-preserving function F computable in deterministic
polynomial time such that, for every constant C, infinitely many input lengths n need more than
C·n gates in any fan-in-2 Boolean circuit (all 16 binary gates allowed) computing F on n-bit
inputs. (Single-output functions in NP are the classical form; the TCS500 entry allows n output
bits.)

TCS500 (TCS-0015) states the same target: a total, length-preserving, deterministic
polynomial-time F from {0,1}* to {0,1}* such that, writing F_n for its restriction to n-bit
inputs, for all real C > 0 and all n₀ ≥ 1 there is n ≥ n₀ with CC_B2(F_n) > C·n. Here CC_B2(F_n)
is the least number of gates of a circuit over the full binary basis B2 (unrestricted fan-out and
depth, n inputs, n ordered outputs, free constants) whose output vector equals F_n(x) for every
x in {0,1}^n. The ratio CC_B2(F_n)/n need only be unbounded, not tend to infinity.

Status (problem page): open. No superlinear lower bound is known for an explicit function; the
best explicit B2 lower bound is 3.1n − o(n) (Li and Yang, STOC 2022), and 4n − O(log n) is
claimed in ECCC TR26-260 (Mishra and Santhanam, November 2026, unrefereed).

Direction. `main` asserts the affirmative answer: such an F exists. A Lean disproof of `main`
would show that for every length-preserving polynomial-time F there are C and N such that, at
every length n ≥ N, some circuit with at most C·n gates computes F on n-bit inputs.

Modelling choices.
* Strings. {0,1}* is `List Bool`. Length-preserving means `(F s).length = s.length` for every s
  (so the empty string is mapped to the empty string).
* Polynomial time. Mathlib's deterministic multi-stack Turing machines,
  `Turing.TM2ComputableInPolyTime id id F`: one fixed machine with finitely many states, stacks
  and labels reads the input string bit by bit from its input stack (alphabet `Bool`, encoding
  `id`), halts with exactly the bits of `F s` on its output stack, and takes at most p(|s|)
  steps for a fixed polynomial p with natural coefficients. (Mathlib's halting normal form also
  asks for the other stacks to be empty and the internal state to be reset; doing so costs time
  linear in the input length plus the running time.) Each step executes one of finitely many
  bounded statements, so it costs a constant number of elementary operations. Multi-stack and
  multi-tape machines simulate each other with polynomial overhead, and p(N) ≤ a·(N+1)^d for
  suitable a and d, so this is the usual class of deterministic polynomial-time functions that
  TCS500 describes (a multitape machine with a time bound a·(N+1)^d, writing of the output
  included). The merged statement opg-complexity-of-the-h-factor-problem uses the same Mathlib
  notion.
* Circuits. `Circuit n m` has n input wires and m ordered outputs. Wires 0, ..., n-1 carry the
  input bits. Gate i (for i < size) computes an arbitrary function `Bool → Bool → Bool`, so all
  16 binary gates are allowed, of two wires chosen among the inputs and the gates 0, ..., i-1;
  its value is carried by wire n + i. The two wires may coincide, so unary gates such as
  negation are gates reading one wire twice. Acyclicity is built into the types: gate i reads
  wires of type `Fin (n + i)`. Fan-out is unrestricted, values are shared, and there is no depth
  bound. Each output is any wire, an input or a gate. The size is the number of gates; inputs,
  wires and output designations cost nothing.
* Constants. TCS500 makes the constants 0 and 1 free sources. Here they are not wires, but a gate
  may compute a constant function. A gate fed by a free constant computes a function of its other
  input, which is again a single gate here, so free constants only save the gates of constant
  outputs: for n ≥ 1 the two minimum sizes differ by at most 2. As C ranges over all constants,
  replacing C by C + 2 shows that the lower-bound clause holds in one convention if and only if
  it holds in the other (lengths n ≥ 1 are forced anyway, see below).
* Computing F on n-bit inputs means: for every x : Fin n → Bool, the output string
  `List.ofFn (c.eval x)` equals `F (List.ofFn x)`. `List.ofFn` is a bijection from
  `Fin n → Bool` onto the strings of length n, so this is exact correctness on all of {0,1}^n.
  Since the basis is complete, every length-preserving F is computed at every length by some
  circuit, so the clause about all circuits computing F never holds vacuously: it says that the
  minimum size CC(F_n) exceeds C * n.
* Quantifiers. For every natural C and every N there is n ≥ N such that every circuit computing F
  on n-bit inputs has more than C * n gates. Natural C is equivalent to real C > 0 (use the
  ceiling of C; for C = 0 use C = 1). The length n = 0 never qualifies (the circuit with no gates
  and no outputs computes F on the empty input, and 0 < 0 fails), so this says that the lengths
  n ≥ 1 needing more than C·n gates are unbounded, for every C.
* Not included: the classical single-output form for a language in NP, and other bases such as
  AND, OR and NOT gates (the problem page states the n-output version over B2).
-/

namespace OMA.S_superlinear_circuit_lower_bound

/-- A fan-in-2 Boolean circuit over the full binary basis with `n` inputs and `m` ordered
outputs. Wires `0, ..., n - 1` carry the input bits and wire `n + i` carries the value of
gate `i`. -/
structure Circuit (n m : ℕ) where
  /-- The number of gates. -/
  size : ℕ
  /-- The Boolean function computed by gate `i`: any of the 16 functions `Bool → Bool → Bool`. -/
  op : Fin size → Bool → Bool → Bool
  /-- The first wire read by gate `i`: an input or one of the gates `0, ..., i - 1`. -/
  left : (i : Fin size) → Fin (n + i)
  /-- The second wire read by gate `i` (it may equal the first one). -/
  right : (i : Fin size) → Fin (n + i)
  /-- The wire carrying output bit `j`: an input or a gate. -/
  output : Fin m → Fin (n + size)

namespace Circuit

variable {n m : ℕ}

/-- The values, on input `x`, of the first `n + k` wires: the `n` input bits followed by the
values of gates `0, ..., k - 1`. -/
def wireValues (c : Circuit n m) (x : Fin n → Bool) :
    (k : ℕ) → k ≤ c.size → Fin (n + k) → Bool
  | 0, _ => x
  | k + 1, hk => fun w =>
    if hw : (w : ℕ) < n + k then
      -- an input or one of the gates 0, ..., k - 1
      c.wireValues x k (Nat.le_of_succ_le hk) ⟨w, hw⟩
    else
      -- the wire n + k: gate k applied to the values of the two wires it reads
      c.op ⟨k, hk⟩ (c.wireValues x k (Nat.le_of_succ_le hk) (c.left ⟨k, hk⟩))
        (c.wireValues x k (Nat.le_of_succ_le hk) (c.right ⟨k, hk⟩))

/-- Output bit `j` of the circuit on input `x`. -/
def eval (c : Circuit n m) (x : Fin n → Bool) (j : Fin m) : Bool :=
  c.wireValues x c.size le_rfl (c.output j)

end Circuit

/-- The circuit `c` computes `F` on `n`-bit inputs: on every input string of length `n` its
output string is the value of `F`. -/
def Computes {n : ℕ} (c : Circuit n n) (F : List Bool → List Bool) : Prop :=
  ∀ x : Fin n → Bool, List.ofFn (c.eval x) = F (List.ofFn x)

/-- Affirmative answer: some length-preserving function computable in deterministic polynomial
time needs, for every constant `C`, more than `C * n` gates at infinitely many input lengths `n`. -/
theorem main :
    ∃ F : List Bool → List Bool,
      (∀ s, (F s).length = s.length) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id F) ∧
      ∀ C N : ℕ, ∃ n ≥ N, ∀ c : Circuit n n, Computes c F → C * n < c.size := by
  sorry

end OMA.S_superlinear_circuit_lower_bound

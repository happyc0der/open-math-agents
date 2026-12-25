import Mathlib

/-!
# Deterministic polynomial-time construction of a prime of a given bit length

Source: the TCS500 catalogue of Michal Koucký and Václav Rozhoň, card TCS-7265,
https://vaclavrozhon.github.io/TCS500/ , with its Lean declaration `TCS500.Full.D.primeByLength`
(Atlas500/GroupD/Arithmetic.lean, line 64, commit b8c7c680650176a0e5b4a613c7f16a5b1df24065;
machine model in Atlas500/GroupD/BitMachine.lean). The card cites P. Dixon, A. Pavan and
N. V. Vinodchandran, MFCS 2018, and Z. Lu and I. C. Oliveira, ECCC TR22-081, for the question.
Problem: https://lefttosolve.com/p/tcs500-7265-deterministic-polynomial-time-constructi
Credit: @happyc0der

The card asks: is there a uniform deterministic algorithm that constructs a prime of every
requested bit length in polynomial bit time? The input is the unary string 1^n, for any integer
n ≥ 2. The output must be the binary expansion of some prime p with 2^(n-1) ≤ p < 2^n; any prime
in this interval will do. Its precise assertion is: there are a deterministic program A and
integers C, k ≥ 1 such that for every n ≥ 2 some output y satisfies HaltWithin(A, 1^n, y, C n^k)
and PrimeOutput(n, y), where HaltWithin(A, x, y, T) means that A, run on x, reaches its halt
state after at most T transitions having produced exactly y, and PrimeOutput(n, y) means that y
has exactly n bits, its first bit is 1 and the number it denotes is prime. One program and one
polynomial bound must work for every length. The declaration reads

  ∃ (m : Machine) (C k : Nat), 1 ≤ C ∧ 1 ≤ k ∧ ∀ n, 2 ≤ n → ∃ p : Nat, Nat.Prime p ∧
    2^(n-1) ≤ p ∧ p < 2^n ∧ detRun m (List.replicate n true) (C*n^k) = some (true, bin p)

`main` below is this assertion, the positive answer, with the machine model replaced by Mathlib's
(see below); everything else is kept. A proof of `¬ main` answers the question negatively: every
deterministic program and every polynomial bound C n^k fail at some length n ≥ 2 (by running
too long, not halting, or outputting anything but an n-bit prime).

Modelling choices:
* Machines. The source uses a deterministic multitape machine with a read-only input tape,
  finitely many semi-infinite work tapes, finite alphabets and a binary output stream, one
  transition per step. Here a machine is a Mathlib multi-stack Turing machine
  (`Turing.FinTM2`, bundled with identifications of its input and output stack alphabets with
  `Bool` as `Turing.TM2ComputableAux Bool Bool`): finitely many stacks, labels and internal
  states, and every stack alphabet is required to be finite, as the source's tape alphabets
  are. A run is `Turing.TM2OutputsInTime`: the machine starts with the input bits on its input
  stack (first bit on top) and everything else empty, and after at most t steps reaches the
  halting configuration whose output stack holds exactly the output bits (first bit on top),
  all other stacks being empty and the internal state reset. Time is the number of steps; each
  step executes one statement of the fixed finite program, that is, boundedly many stack
  operations.
* The two models agree on this question. A tape is two stacks and a stack is a tape, so each
  model simulates the other with O(1) steps per step; the start and the end of a simulated run
  (copying the input onto a work tape, emptying the work stacks, putting the n output bits in
  order on the output stack or emitting them on the output stream) cost O(T + n) more steps
  for a run of T steps on an input of length n. These overheads turn a bound C n^k into one of
  the form C' n^k' with C', k' ≥ 1 depending only on the machine, so `main` holds exactly when
  the declaration holds. The declaration also requires the run to stop in its accepting mode
  (`some (true, …)`); a machine that halts with the right output can always be made to accept,
  so this adds no condition, and a multi-stack machine has no such flag.
* Input: the unary string 1^n is `List.replicate n true`, of length n (the input size), as in the
  declaration. Inputs other than 1^n with n ≥ 2 impose no requirement, as on the card.
* Output: `bin p`, the ordinary binary expansion of p, most significant bit first and without
  leading zeros, defined exactly as the declaration's `bin p = binWidth (p.log2 + 1) p`. For
  2^(n-1) ≤ p < 2^n it has exactly n bits and starts with `true`, so the clause
  ∃ p, p prime, 2^(n-1) ≤ p < 2^n and the output is `bin p` is the card's PrimeOutput(n, y).
* Constants: C and k are natural numbers ≥ 1 and the bound is C * n ^ k at every n ≥ 2; the
  machine and the constants are chosen before n, as on the card.
* Mathlib's `Turing.TM2ComputableInPolyTime` is not used: it asks for a total function computed on
  every input, and its binary encoding `Computability.encodeNat` is least significant bit first.
  The per-input form through `Turing.TM2OutputsInTime` keeps the declaration's quantifiers and
  output format literally.

Status, from the card (reviewed 2026-09-16, solution search 2026-11-23) and the problem page
(no solution known as of December 2026): open. Primality is decidable in deterministic
polynomial time, but the unconditional deterministic construction recorded on the card takes
time 2^((1/2 + o(1)) n). Chen, Lu, Oliveira, Ren and Santhanam (FOCS 2023; J. ACM 73 (2026))
give a polynomial-time randomized algorithm that, for infinitely many lengths n, outputs one
fixed n-bit prime with high probability (a pseudodeterministic construction); it does not give
`main`. Polynomial-time constructions are known under unproved hypotheses, for instance
Cramér's prime-gap conjecture.
-/

namespace OMA.S_tcs500_7265_deterministic_polynomial_time_constructi

/-- The ordinary binary expansion of `p`, most significant bit first: the bits of `p` at positions
`log2 p, …, 1, 0` (the TCS500 `bin`). For `p > 0` its first bit is `true`, so there is no leading
zero; for `2 ^ (n - 1) ≤ p < 2 ^ n` it has exactly `n` bits. -/
def bin (p : ℕ) : List Bool :=
  (List.range (p.log2 + 1)).reverse.map p.testBit

/-- `HaltWithin A x y t`: run on the input bits `x`, the machine `A` halts after at most `t` steps
with exactly the bits `y` on its output stack (and every other stack empty). -/
def HaltWithin (A : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime A.tm (x.map A.inputAlphabet.invFun)
    (some (y.map A.outputAlphabet.invFun)) t)

/-- TCS-7265 (`primeByLength`), the positive answer: one deterministic machine `A` with finite
stack alphabets and constants `C, k ≥ 1` such that for every `n ≥ 2`, run on the unary input
`1^n`, `A` halts within `C * n ^ k` steps and outputs the binary expansion of a prime `p` with
`2 ^ (n - 1) ≤ p < 2 ^ n`. A proof of the negation answers the question negatively. -/
theorem main :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (C k : ℕ),
      (∀ s, Finite (A.tm.Γ s)) ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧
        HaltWithin A (List.replicate n true) (bin p) (C * n ^ k) := by
  sorry

end OMA.S_tcs500_7265_deterministic_polynomial_time_constructi

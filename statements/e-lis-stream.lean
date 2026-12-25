import Mathlib

/-!
# Polylog-space one-pass streaming estimate of LIS length

Source: https://www.wisdom.weizmann.ac.il/~robi/papers/GJKK-stream-SODA07.pdf
Credit: @happyc0der

The problem page asks: Is there a randomized one-pass streaming algorithm using polylog(n) bits
that, on every length-n sequence over {1..n}, outputs with probability ≥ 2/3 a value between L/2
and L, where L is the length of the longest increasing subsequence? As an answer it accepts a
polylog-space randomized algorithm, or an n^Ω(1) randomized space lower bound.

Background. Gopalan, Jayram, Krauthgamer and Kumar (Estimating the sortedness of a data stream,
SODA 2007, the source) give a deterministic one-pass algorithm approximating the LIS length within
a factor 1 + ε in O(√(n/ε) log n) space, and the lower bounds of Gál and Gopalan and of Ergün and
Jowhari show that deterministic algorithms cannot do much better. Open Problem 44 of sublinear.info
(Amit Chakrabarti, Bertinoro 2011) asks for the randomized streaming space complexity of computing
a 2-approximation of the LIS length, in one pass or a constant number of passes, and notes that the
deterministic lower-bound arguments go through communication problems whose randomized
communication complexity is O(log n), so a different approach is needed.

`main` asserts the positive answer: polylogarithmic space suffices. A proof of the negation of
`main` answers no: it says that, for every c, some n ≥ 2 admits no randomized algorithm with
c * (log₂ n)^c bits, which follows from any superpolylogarithmic lower bound, in particular from
an n^Ω(1) one.

Modelling choices.
* Input. A length-n sequence over {1, ..., n} is `a : Fin n → Fin n`; the value `a i` stands for
  `a i + 1` (a shift does not change which subsequences increase). The stream is
  a 0, a 1, ..., a (n - 1), in this order, and n is known in advance (one algorithm for each n).
* L is `lis a`: the largest k such that some strictly increasing `f : Fin k → Fin n` (positions)
  makes `a ∘ f` strictly increasing (values). Increasing means strictly increasing, the usual
  meaning of LIS and the one of the TCS500 formal version linked from the problem page (which uses
  `List.Pairwise (· < ·)` on a sublist): equal values never extend an increasing subsequence.
* Memory and one pass. A deterministic one-pass algorithm with s bits of memory, `DetAlg n s`, is
  a finite automaton with the 2^s memory states `Fin (2 ^ s)`: an initial state, a transition
  `step` that reads one stream symbol, and an output map applied to the final state. `DetAlg.run`
  folds `step` over the stream from left to right, so every symbol is read once, in order, and
  only the s-bit state survives between symbols. The transition and output maps are arbitrary
  functions (nonuniform model, no time bound), as in streaming lower bounds: an explicit algorithm
  gives such automata, so a yes-answer of the usual kind proves `main`, while lower bounds proved
  through communication complexity hold for nonuniform algorithms and, when superpolylogarithmic,
  disprove it.
* Randomness. A randomized algorithm is a probability distribution `μ : PMF (DetAlg n s)` on s-bit
  deterministic algorithms (public coins: random bits are not charged to the space), and the
  success probability on input a is the μ-probability that the output lies in [L/2, L]. For the
  polylog question this is the same as the usual private-coin model, taken nonuniformly as
  everywhere in this file, in which coins are tossed during the pass and must be stored to be
  used again:
  - a private-coin algorithm with s bits gives, after adding a step counter of ⌈log₂ (n + 1)⌉ bits
    (so that fresh coins can be drawn at every step), a distribution over deterministic automata
    with s + O(log n) bits and the same success probabilities;
  - conversely, given μ, run k = O(1) independent copies side by side (k * s bits) and output the
    median of the k outputs; the median lies in [L/2, L] whenever more than half of the outputs
    do, so for a suitable constant k this succeeds with probability at least 0.9 on every input.
    By the argument of Newman's theorem (Hoeffding bound and a union bound over the n^n inputs),
    there is a list of t = 2^m = O(n log n) of these amplified automata such that on every input
    more than 70 percent of the list succeed; an algorithm that tosses m = O(log n) coins at the
    start, stores the resulting index and runs that automaton of the list is a private-coin
    algorithm with k * s + O(log n) bits and success probability above 2/3. The list is only
    shown to exist, which is why this direction needs the nonuniform model.
  As with the step counter above (a counter costs O(log n) bits), letting `step` also see the
  position in the stream would change the space by O(log n) only. Using `PMF` loses nothing:
  `DetAlg n s` is a countable type, and finitely many coin tosses give a finitely supported
  distribution.
* Output. The output is a natural number v, and success means L ≤ 2 * v and v ≤ L, which is
  L/2 ≤ v ≤ L without division. Real-valued outputs would not help: if a real number lies in
  [L/2, L] then so does its ceiling, since L is an integer.
* Polylog. For one constant c and every n ≥ 2 the memory is at most c * (log₂ n)^c bits, where
  `Nat.log 2 n` is the floor of log₂ n. Asking this for every n ≥ 2 rather than for all large n
  changes nothing: (log₂ n)^c ≥ 1 for n ≥ 2, and finitely many small n can be absorbed into c,
  since for each fixed n the LIS can be computed exactly with finitely many bits. The cases
  n ≤ 1 are trivial and have log₂ n = 0, so they are left out.
* Probability. Success probability at least 2/3 on every input, as on the problem page. By the
  median trick above any constant above 1/2 gives the same notion up to a constant factor in
  space.

Status: open. For constant-factor approximation the deterministic one-pass space is √n up to
logarithmic factors (upper bound from the source, lower bounds of Gál and Gopalan and of Ergün and
Jowhari, extended to every constant factor by later work). For randomized algorithms the problem
page lists only lower bounds of the Ω(log² n) type, and Li and Zheng (arXiv 2309.01208, 2023)
state that no nontrivial randomized space lower bound is known for any constant-factor
approximation of the LIS length in the streaming model; the problem page cites ECCC report 2025/197
calling the question one of the few longstanding open problems in one-pass streaming.

The problem page also links a formal version in the TCS500 project, `polylogSpaceLIS`
(Atlas500/GroupA/Streams.lean, line 153 at the linked commit b8c7c68). It asks the same yes/no
polylog question, with the same strict LIS (`List.Pairwise (· < ·)` on a sublist) and the same
success condition: with probability at least 2/3 the output is `bin k` for a number k with
`k ≤ lis xs ∧ lis xs ≤ 2 * k`. Its model is a single uniform machine that is given n in binary,
reads the self-delimiting binary codes of the n numbers in one pass, tosses a private coin at
every step, halts on every coin sequence, and uses, in the worst case over inputs and coins, at
most C times a fixed power of logSize n = ⌊log₂ (n + 1)⌋ + 1 bits of space (state, work tapes
and output) for every n ≥ 1. `polylogSpaceLIS` implies `main`: between two stream symbols such a
machine is described by its configuration and by the number of steps taken so far, which says
which coin comes next. With space s both fit in O(s + log n) bits; for the step count this holds
because on each coin sequence the machine never repeats a configuration before halting
(repeating the coins in between would make it run forever), so it halts within 2^O(s + log n)
steps. Fixing the coins in advance therefore turns the machine into a distribution over automata
with O(s + log n) bits, as in `main`, with the same success probabilities. Hence a proof of the
negation of `main` refutes `polylogSpaceLIS`. The converse is not automatic: `main` is the
nonuniform, public-coin form of the same question, as described above. The same file also states
TCS0969 (line 73), which asks for the exact randomized space rate in that machine model; this
file states the yes/no polylog question of the problem page.
-/

namespace OMA.S_e_lis_stream

open scoped ENNReal

/-- A deterministic one-pass streaming algorithm with `s` bits of memory for streams of length
`n` over the alphabet `Fin n`: a finite automaton with the `2 ^ s` memory states `Fin (2 ^ s)`,
an initial state, a transition reading one stream symbol, and an output map applied to the final
state. The maps are arbitrary functions (nonuniform model). -/
structure DetAlg (n s : ℕ) where
  /-- the memory state before the first symbol -/
  init : Fin (2 ^ s)
  /-- the new memory state after reading one symbol in the given state -/
  step : Fin (2 ^ s) → Fin n → Fin (2 ^ s)
  /-- the output, computed from the memory state after the last symbol -/
  out : Fin (2 ^ s) → ℕ

/-- The output of `D` on the stream `a 0, a 1, ..., a (n - 1)`, read once from left to right. -/
def DetAlg.run {n s : ℕ} (D : DetAlg n s) (a : Fin n → Fin n) : ℕ :=
  D.out ((List.ofFn a).foldl D.step D.init)

/-- The length of a longest strictly increasing subsequence of `a 0, a 1, ..., a (n - 1)`: the
largest `k` such that some strictly increasing choice of positions `f : Fin k → Fin n` carries
strictly increasing values `a ∘ f`. The set is nonempty (`k = 0`) and bounded by `n`. -/
noncomputable def lis {n : ℕ} (a : Fin n → Fin n) : ℕ :=
  sSup {k : ℕ | ∃ f : Fin k → Fin n, StrictMono f ∧ StrictMono (a ∘ f)}

/-- Yes-answer: there is a constant `c` such that for every `n ≥ 2` some randomized one-pass
streaming algorithm (a probability distribution `μ` over deterministic one-pass algorithms) with
at most `c * (log₂ n) ^ c` bits of memory outputs, on every length-`n` sequence over `{1, ..., n}`,
a value `v` with `L / 2 ≤ v ≤ L` (written `L ≤ 2 * v ∧ v ≤ L`) with probability at least `2 / 3`,
where `L` is the length of a longest strictly increasing subsequence. A disproof answers no. -/
theorem main : ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ s : ℕ, s ≤ c * Nat.log 2 n ^ c ∧
    ∃ μ : PMF (DetAlg n s), ∀ a : Fin n → Fin n,
      (2 / 3 : ℝ≥0∞) ≤ μ.toOuterMeasure {D | lis a ≤ 2 * D.run a ∧ D.run a ≤ lis a} := by
  sorry

end OMA.S_e_lis_stream

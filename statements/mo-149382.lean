import Mathlib

/-!
# Irreducibility testing and factoring

Source: https://mathoverflow.net/questions/149382
Credit: @happyc0der

The question, in the words of its author (who spells the second name Novicin): it is a
result of van Hoeij and Novicin (Algorithmica, 2012) that factoring polynomials of degree
d over the integers can be done in O(d^6 + d^4 log^2 A) time, where A is the coefficient
bound; the question is, can irreducibility be (deterministically) tested any faster?
The site brief records what
counts as a solution: a deterministic irreducibility test with a provably better
worst-case complexity bound.  So `main` asserts the YES answer -- some deterministic
machine decides irreducibility of f in the integer polynomial ring in time
o(d^6 + d^4 log^2 A) -- and refuting `main` answers the question NO.

## Modelling choices

* Input.  A polynomial is presented by the dense list of its coefficients c_0, ..., c_d,
  low degree first (`PolyInput`), and `toPoly` is the polynomial it denotes;
  `(toPoly l).coeff i = l.getD i 0` is proved in scratch.

* Encoding.  `encodeInput` writes the common coefficient width w = `width l` (the number
  of binary digits of the largest absolute value, `Nat.size (height l)`) in unary, as w
  ones followed by a zero, and then one fixed-width block per coefficient, low degree
  first; a block is a sign bit (true for a negative coefficient) followed by the w low
  binary digits of the absolute value.  Hence the encoded length is
  (w + 1) * (number of coefficients + 1), proved in scratch: the usual dense bit size,
  of order d log A.  Sign-and-magnitude is used rather than two-s complement; the length
  is the same and the blocks are easier to read.  `encodeInput` is injective (brute-forced
  in scratch on 400 short lists); the unary width prefix is what makes it so.

* The decided predicate is Mathlib's `Irreducible` for `Polynomial ℤ`, exactly the
  irreducibility of f in the integer polynomial ring that the source asks about: not
  irreducibility over the rationals, and with no primitivity or squarefreeness added.
  Over the integers the constant factors matter, and the statement keeps that:
  `toPoly [2] = C 2` is irreducible, `toPoly [6] = C 6` is not, `toPoly [2, 2]` is
  2 * (X + 1) and is not, `toPoly [0, 1] = X` is.  All four are checked in scratch.

* d and A.  d is `deg l`, Mathlib's `natDegree` of `toPoly l`; A is `height l`, the
  supremum of the absolute values of the coefficients.  The source says the coefficients
  are bounded in absolute value by A, so A ranges over upper bounds; the comparison
  function is monotone in A, so demanding the bound for every admissible A (every
  A at least `height l`) is the same as demanding it for A = `height l`, the strongest
  instance.  `height l` is therefore faithful and simpler.

* The machine.  `Turing.TM2Computable encodeInput id solve` is a Mathlib TM2 with input
  alphabet Bool which, on the encoding of every input, halts with output `solve l`.  TM2
  is deterministic by construction, its step function being a map from configurations to
  at most one configuration, which is what the question means by deterministically.  Its
  initial and halting configurations differ in their program label, so a machine can never
  answer in zero steps (checked against Mathlib).  The function
  `solve` is pinned by the two correctness clauses: it takes only the values [true] and
  [false], and it is [true] exactly on the irreducible polynomials, so it carries no
  freedom.  TM2 is the machine model of the merged statements that state running-time
  bounds.  The comparison bound of van Hoeij and Novocin is a bit-complexity bound, and
  TM2 step counts differ from bit operations on a random-access machine by polynomial
  factors; the source names no machine model, Mathlib offers only this one, and the Lean
  statement therefore asks for o(d^6 + d^4 log^2 A) TM2 steps.

* The running time is bounded per input, and not through the field
  `Turing.TM2ComputableInTime.time`.  That field is a function of the input length alone,
  and the length does not determine the pair (d, A): the canonical inputs of encoded
  length 66 include one with d = 31 and A = 1 and one with d = 1 and A about 2^20, whose
  values of d^6 + d^4 log^2 A differ by a factor of about 4.6 million (computed in
  scratch).  Bounding `time (length)` by eps * (d^6 + d^4 log^2 A) would impose the
  smallest of those values on every input of that length, which is much stronger than the
  source asks.  The clause instead gives a step count T, at most
  eps * (d^6 + d^4 log^2 A), within which the machine reaches its halting configuration
  with output `solve l`, spelled with Mathlib's `Turing.TM2OutputsInTime` -- the same
  predicate that `TM2ComputableInTime.outputsFun` uses.  In Mathlib that is data rather
  than a proposition, hence the `Nonempty`; the run of a deterministic machine is unique,
  so nothing is lost.

* Little-o of this two-parameter function is rendered as: for every eps > 0 the bound
  holds from some encoded input length on.  For canonical inputs of degree at least 1 the
  encoded length tends to infinity exactly when d + log A does, which is exactly when
  d^6 + d^4 log^2 A does, so the length is the right place for the threshold.  `Real.log`
  is the natural logarithm; a change of base scales log^2 A by a constant, which the
  quantifier over eps absorbs.

* The asymptotic clause is read on inputs with 1 ≤ `deg l` and `l.length = deg l + 1`.
  The second condition says the list is the dense list of the d + 1 coefficients with no
  trailing zeros, the representation the quoted bound is about; a padded list such as
  [0, 1, 0, 0, 0] denotes the same polynomial X but can be arbitrarily long, and no
  machine can even read it within eps * (1 + 0).  The first condition drops the constant
  polynomials, for which d = 0 makes d^6 + d^4 log^2 A vanish identically, so that no
  machine at all satisfies the literal inequality there -- the O bound of van Hoeij and
  Novocin is likewise empty at d = 0.  Correctness, by contrast, is required on every
  input, padded lists and constants included.

* Not trivially unsatisfiable: a machine must read its input, and a scratch computation
  shows that the necessary condition length ≤ eps * (d^6 + d^4 log^2 A) does hold from
  some length on, the supremum of length / (d^6 + d^4 log^2 A) over canonical inputs of
  length at least N falling from about 0.47 at N = 50 to about 0.0038 at N = 5000.

## Status

Open.  The MathOverflow page has no answers and no resolving comment, and the asker
reports finding nothing; the site brief lists the problem as open.
-/

namespace OMA.S_mo_149382

/-- A polynomial over the integers, presented by its coefficients c_0, ..., c_d,
low degree first. -/
abbrev PolyInput := List ℤ

/-- The polynomial denoted by a coefficient list. -/
noncomputable def toPoly (l : PolyInput) : Polynomial ℤ :=
  ∑ i ∈ Finset.range l.length, Polynomial.C (l.getD i 0) * Polynomial.X ^ i

/-- The degree d of the input polynomial. -/
noncomputable def deg (l : PolyInput) : ℕ := (toPoly l).natDegree

/-- The coefficient bound A of the input: the supremum of the absolute values. -/
def height (l : PolyInput) : ℕ := l.foldr (fun c m => max c.natAbs m) 0

/-- The common width of a coefficient block: the number of binary digits of A. -/
def width (l : PolyInput) : ℕ := Nat.size (height l)

/-- The w low binary digits of a natural number, least significant first. -/
def natBlock (w n : ℕ) : List Bool := (List.range w).map fun i => n.testBit i

/-- One coefficient block: a sign bit, true for a negative coefficient, followed by the
w low binary digits of the absolute value. -/
def intBlock (w : ℕ) (c : ℤ) : List Bool := decide (c < 0) :: natBlock w c.natAbs

/-- The input encoding: the block width in unary, as that many ones and then a zero,
followed by one block per coefficient, low degree first. -/
def encodeInput (l : PolyInput) : List Bool :=
  List.replicate (width l) true ++ false :: (l.map (intBlock (width l))).flatten

theorem main :
    ∃ (solve : PolyInput → List Bool)
      (machine : Turing.TM2Computable encodeInput id solve),
      (∀ l : PolyInput, solve l = [true] ∨ solve l = [false]) ∧
      (∀ l : PolyInput, solve l = [true] ↔ Irreducible (toPoly l)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l : PolyInput,
        1 ≤ deg l → l.length = deg l + 1 → N ≤ (encodeInput l).length →
        ∃ T : ℕ,
          (T : ℝ) ≤ ε * ((deg l : ℝ) ^ 6
              + (deg l : ℝ) ^ 4 * Real.log (height l : ℝ) ^ 2) ∧
          Nonempty (Turing.TM2OutputsInTime machine.tm
            (List.map machine.inputAlphabet.invFun (encodeInput l))
            (some (List.map machine.outputAlphabet.invFun (solve l))) T)) := by
  sorry

end OMA.S_mo_149382

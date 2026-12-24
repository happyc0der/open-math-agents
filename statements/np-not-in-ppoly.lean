import Mathlib

/-!
# Does NP have polynomial-size circuits?

Source: https://arxiv.org/abs/2611.16096 (E. A. Hirsch and I. Volkovich, The Ultimate Karp-Lipton
Collapse), as cited by the Left to Solve problem np-not-in-ppoly, together with the problem page's
second reference, the TCS500 catalogue entry TCS-0021, NP versus P/poly
(https://vaclavrozhon.github.io/TCS500/catalog.csv), whose card and shared definitions fix the
conventions used below.
Credit: @happyc0der

The claim (problem page). Is there a language in NP that cannot be decided by any family of
Boolean circuits of polynomial size (NP ⊄ P/poly)? Exactly: some L in NP such that for all C, k
infinitely many n have no circuit of size ≤ C(n+1)^k for L restricted to n-bit inputs.

TCS500 (TCS-0021) states the same target: does there exist one language L ∈ NP such that for all
integers C, k, n₀ ≥ 1 there is n ≥ n₀ with CC_DM(L_n) > C(n+1)^k? Here L_n is the characteristic
function of L on n-bit strings and CC_DM(L_n) is the least number of gates of a circuit over binary
AND, binary OR and unary NOT that computes L_n exactly; constants, inputs and wires are free, an
output may be an input, a constant or a gate, and the circuit may be chosen independently at each
length, including n = 0. The language is chosen before C, k and n₀. The source paper uses the same
class P/poly (polynomial-size circuits, equivalently polynomial-time computation with advice of
polynomial length depending only on the input length) and treats NP ⊆ P/poly as an unproved
hypothesis.

Status: open. NP ⊄ P/poly implies P ≠ NP. By Karp and Lipton, NP ⊆ P/poly would collapse the
polynomial hierarchy; the source pushes that collapse down to its class OM.

Direction. `main` asserts the conjectured answer: yes, NP ⊄ P/poly. A Lean proof of the negation
of `main` would show NP ⊆ P/poly: for every language L in NP there are C, k and N such that at
every length n ≥ N some circuit with at most C(n+1)^k gates computes L on n-bit inputs (and then
at every length, after enlarging C).

Modelling choices.
* Strings and languages. {0,1}* is `List Bool`, and a language is its characteristic function
  `L : List Bool → Bool` (x ∈ L iff `L x = true`), total on all strings, the empty one included.
* NP (TCS500 shared definition of NP). `L ∈ NP` iff there are a polynomial `p` with natural
  coefficients and a verifier `V : List Bool × List Bool → Bool` computed in polynomial time such
  that, for every x, `L x = true` iff some witness w with |w| ≤ p(|x|) has `V (x, w) = true`.
  Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime`: one fixed machine with finitely
  many stacks, labels and internal states (`Turing.FinTM2`) receives the pair (x, w) on its input
  stack as `x.map Sum.inl ++ w.map Sum.inr` over the alphabet `Bool ⊕ Bool` (Mathlib's
  `encodingProd` of two identity list encodings), halts on every pair with exactly the bit
  `V (x, w)` on its output stack (`encodeBool b = [b]`), and takes at most q(|x| + |w|) steps for
  a fixed polynomial q. (Mathlib's halting normal form also empties the other stacks and resets
  the internal state; doing so costs time linear in the input length plus the running time.)
  Each step executes one of finitely many bounded statements, so it costs a constant number of
  elementary operations. TCS500 instead uses a multitape bit machine and the
  pair encoding 1^|x| 0 x w; both input formats convert into each other in polynomial time, and
  multi-stack and multi-tape machines simulate each other with polynomial overhead (a tape is two
  stacks), so the class NP is the same. The verifier and the bounds are fixed for the language,
  and the verifier must halt on every pair, as in TCS500. The merged statement mo-107830 uses the
  same verifier form of NP with the same pair encoding.
* Circuits (TCS500 DM convention). `Circuit n` has n inputs and one output. Gate i (for
  i < size) is a binary AND, a binary OR or a unary NOT of wires of type `Wire n i`: an input bit
  x_j, one of the constants false and true, or the output of one of the gates 0, ..., i - 1.
  Acyclicity is therefore built into the types; fan-out is unrestricted and there is no depth
  bound. The output is any wire: an input, a constant or a gate. The size is the number of gates,
  every AND, OR and NOT gate costing one, while inputs, constants, wires and the output
  designation are free. Another fixed complete basis of fan-in at most two, such as all sixteen
  binary gates, changes minimum sizes by at most a constant factor, which the quantifier over C
  absorbs.
* Computing L on n-bit inputs: `Computes c L` says `c.eval x = L (List.ofFn x)` for every
  x : Fin n → Bool, where input wire j carries bit j of the string. `List.ofFn` is a bijection
  from `Fin n → Bool` onto the strings of length n, so this is exact correctness on all of
  {0,1}^n. The basis is complete (every Boolean function has a circuit, for instance from its
  disjunctive normal form, and at n = 0 the output can be a constant), so the clause saying that
  no circuit with at most C(n+1)^k gates computes L on n-bit inputs is never vacuous: it says
  CC_DM(L_n) > C(n+1)^k.
* Quantifiers. `∃ L ∈ NP` comes first, so L cannot depend on C, k or N. Then for all natural
  C, k and N there is n ≥ N with no such circuit: for every polynomial bound, infinitely many
  lengths beat it. Natural C and k with 0 allowed, and N ≥ 0, give the same statement as the
  ranges C, k, n₀ ≥ 1 of TCS500, since C(n+1)^k only grows with C and k and the case N = 0
  follows from N = 1; a real constant C > 0 can be replaced by its ceiling. Exceeding each bound at
  arbitrarily large lengths suffices; nothing is required at all large lengths. As TCS500 notes,
  this is exactly L ∉ P/poly: a bound holding at all lengths n ≥ N extends to all lengths after
  enlarging C, because the finitely many shorter lengths have circuits of some size.
* Not included: any uniformity condition on the circuits (none is required), restricted circuit
  classes (bounded depth, formulas, monotone circuits), and classes other than NP.
-/

namespace OMA.S_np_not_in_ppoly

open Computability

/-- NP in verifier form: a polynomial `p` and a verifier `V` computed in polynomial time by a
Mathlib multi-stack Turing machine (reading the pair `(x, w)` as `x.map Sum.inl ++ w.map Sum.inr`
and outputting the single bit `V (x, w)`) such that `x` is in the language iff some witness `w`
of length at most `p (|x|)` has `V (x, w) = true`. -/
def NP : Set (List Bool → Bool) :=
  {L | ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime
        (encodingProd (encodingList Bool) (encodingList Bool)).encode encodeBool V) ∧
      ∀ x : List Bool,
        (L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true)}

/-- A wire that gate `i` of a circuit with `n` inputs may read: an input bit, a constant, or the
output of one of the gates `0, ..., i - 1`. -/
inductive Wire (n i : ℕ) where
  /-- The input bit number `j`. -/
  | input (j : Fin n)
  /-- The constant `b` (a free source). -/
  | const (b : Bool)
  /-- The output of gate number `j`, one of the gates `0, ..., i - 1`. -/
  | gate (j : Fin i)

/-- A gate of the De Morgan basis whose arguments are wires of type `W`. -/
inductive Gate (W : Type) where
  /-- Binary AND. -/
  | and (a b : W)
  /-- Binary OR. -/
  | or (a b : W)
  /-- Unary NOT. -/
  | not (a : W)

/-- The value carried by a wire, given the input bits `x` and the values `g` of the earlier
gates. -/
def Wire.value {n i : ℕ} (x : Fin n → Bool) (g : Fin i → Bool) : Wire n i → Bool
  | .input j => x j
  | .const b => b
  | .gate j => g j

/-- The value computed by a gate, given the values `v` of its argument wires. -/
def Gate.value {W : Type} (v : W → Bool) : Gate W → Bool
  | .and a b => v a && v b
  | .or a b => v a || v b
  | .not a => !v a

/-- A Boolean circuit over the De Morgan basis (binary AND, binary OR, unary NOT) with `n` inputs
and one output. Gate `i` reads only inputs, constants and the gates `0, ..., i - 1`, so the
circuit is acyclic. Its size is the number of gates. -/
structure Circuit (n : ℕ) where
  /-- The number of gates. -/
  size : ℕ
  /-- Gate number `i`: its operation and the wires it reads. -/
  gate : (i : Fin size) → Gate (Wire n i)
  /-- The output wire: an input, a constant or a gate. -/
  output : Wire n size

namespace Circuit

variable {n : ℕ}

/-- The values, on input `x`, of the gates `0, ..., k - 1`. -/
def gateValues (c : Circuit n) (x : Fin n → Bool) : (k : ℕ) → k ≤ c.size → Fin k → Bool
  | 0, _ => fun j => j.elim0
  | k + 1, hk => fun j =>
    if hj : (j : ℕ) < k then
      -- one of the gates 0, ..., k - 1
      c.gateValues x k (Nat.le_of_succ_le hk) ⟨j, hj⟩
    else
      -- gate k, applied to the values of the wires it reads
      (c.gate ⟨k, hk⟩).value (Wire.value x (c.gateValues x k (Nat.le_of_succ_le hk)))

/-- The output of the circuit on input `x`. -/
def eval (c : Circuit n) (x : Fin n → Bool) : Bool :=
  c.output.value x (c.gateValues x c.size le_rfl)

end Circuit

/-- The circuit `c` computes the language `L` on all inputs of length `n`: on every input
`x : Fin n → Bool` its output is the membership bit of the string `x 0, x 1, ..., x (n - 1)`. -/
def Computes {n : ℕ} (c : Circuit n) (L : List Bool → Bool) : Prop :=
  ∀ x : Fin n → Bool, c.eval x = L (List.ofFn x)

/-- NP ⊄ P/poly: some language in NP has, for all constants `C` and `k`, infinitely many input
lengths `n` at which no circuit with at most `C * (n + 1) ^ k` gates computes it. -/
theorem main :
    ∃ L : List Bool → Bool, L ∈ NP ∧
      ∀ C k N : ℕ, ∃ n ≥ N,
        ¬ ∃ c : Circuit n, c.size ≤ C * (n + 1) ^ k ∧ Computes c L := by
  sorry

end OMA.S_np_not_in_ppoly

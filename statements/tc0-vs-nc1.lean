import Mathlib

/-!
# Is TC0 strictly weaker than NC1?

Source: https://eccc.weizmann.ac.il/report/2026/039/
Credit: @happyc0der

The claim (problem page, Left to Solve problem tc0-vs-nc1). Is there a Boolean function family
computable by polynomial-size formulas (NC1) that, for every fixed depth d and polynomial size
bound, cannot be computed by depth-d circuits of AND, OR, NOT and MAJORITY gates of that size
(nonuniform TC0 ≠ NC1)?

The page also cites the TCS500 catalogue entry TCS-6535, Nonuniform TC0 versus NC1
(https://vaclavrozhon.github.io/TCS500/catalog.csv), whose formal version reads: is TC0 ⊊ NC1 for
the nonuniform circuit classes; equivalently, does there exist a Boolean function family
f = (f_n : {0,1}^n → {0,1}) in NC1 such that for every fixed depth d ≥ 1, exponent k ≥ 1 and
constant M ≥ 1 there is an n for which every depth-at-most-d majority circuit computing f_n
exactly has size greater than M(n+1)^k? Its conventions: constants 0 and 1 are available and
there is one designated output; depth is the maximum number of gates on an input-to-output path;
size is the number of gates plus the number of wires, and an input repeated at a gate counts as
a wire at each occurrence; a majority circuit has AND and OR gates of arbitrary positive fan-in,
NOT gates of fan-in one and MAJ gates of arbitrary positive fan-in m whose output is 1 exactly
when strictly more than m/2 inputs are 1 (an even tie gives 0); circuits may share gates; both
classes are nonuniform; the output must be correct on every input.

Status (problem page): open; the best lower bounds for TC0 are slightly superlinear in the
number of wires (Impagliazzo, Paturi and Saks). The cited ECCC report TR26-039 (super-quadratic
lower bounds for depth-2 linear threshold circuits, according to the TCS500 assessment of
TCS-6535) concerns depth-two threshold circuits only. The inclusion TC0 ⊆ NC1 is classical
(iterated addition and majority have logarithmic-depth fan-in-2 circuits), so `main` is
equivalent to TC0 ≠ NC1.

Direction. `main` asserts the affirmative answer, TC0 ⊊ NC1: some family with polynomial-size
formulas has no polynomial-size constant-depth majority circuits. A Lean disproof of `main`
would show nonuniform TC0 = NC1: every family with polynomial-size formulas has, for some d, k
and M, majority circuits of depth at most d and size at most M(n+1)^k at every length n.

Modelling choices.
* Boolean function families. `f : (n : ℕ) → (Fin n → Bool) → Bool`, with `f n` the function
  f_n on n-bit inputs, `true` standing for 1.
* NC1 is taken as the problem page defines it, by polynomial-size formulas. `Formula n` is a
  De Morgan formula tree over the variables `x 0, ..., x (n-1)`: variables, the constants 0 and
  1, NOT, and binary AND and OR (no sharing). Its size counts all nodes, leaves included. The
  family is in NC1 when there are A and c with a formula of size at most A(n+1)^c computing f_n
  exactly, for every n (TCS500 writes M(n+1)^k; other letters are used here only to keep them
  apart from the M and k of the lower-bound clause). Constants make the case n = 0 possible (with no variables and no
  constants there would be no formula at all). Leaf size (TCS500 convention for formulas) and
  node count are polynomially related, so either gives the same class. This class equals the
  logarithmic-depth definition used by TCS500: a fan-in-2 circuit of depth D unfolds into a
  formula with fewer than 2^(D+1) nodes, at most 2(n+1)^b when D ≤ b log2(n+1); conversely every
  formula of size s can be rebalanced into an equivalent formula of depth O(log s) (Spira 1971),
  which is a circuit of depth O(log n) and polynomial size when s is polynomial.
* Majority circuits. `MajCircuit n` has n input bits. Gate i (for i below the number of gates)
  reads wires of type `Wire n i`: an input bit, one of the constants 0 and 1, or one of the gates
  0, ..., i-1, so acyclicity is built into the types and gates may be shared (unrestricted
  fan-out). A gate is NOT of one wire, or AND, OR or MAJ of a list of wires; the list may repeat
  a wire. The designated output is any wire: an input, a constant or a gate.
* MAJ of a list of m wires is true exactly when 2·(number of true entries, counted with
  repetition) > m, that is strictly more than half of its m inputs are 1; an even tie gives 0.
  This is the TCS500 convention. With constants and NOT gates the tie convention does not matter
  anyway: for instance the non-strict majority of m entries is the strict majority of the same
  entries with one constant 1 appended when m is even.
* Fan-in. TCS500 asks for positive fan-in for AND, OR and MAJ. Here an empty list is allowed:
  the empty AND is the constant 1 and the empty OR and MAJ are the constant 0. Such a gate never
  helps, since replacing it by the constant source removes one gate and no path gets longer, so
  for every depth bound the smallest circuits computing a function have the same size in both
  models and the lower-bound clause means the same thing.
* Depth. Inputs and constants have depth 0, a gate has depth 1 plus the largest depth of the
  wires it reads, and the depth of a circuit is the depth of its output wire: the maximum number
  of gates, NOT gates included, on a path that starts at an input or a constant and ends at the
  output. Gates on no path to the output do not count. Counting paths that start at a constant
  changes nothing: a gate that no input reaches computes a constant and can be replaced by a
  constant source, which removes gates and wires and lengthens no path.
* Size. The number of gates plus the number of wires, where every entry of the list of an AND,
  OR or MAJ gate is one wire (repeated entries counted separately) and a NOT gate reads one
  wire; the output designation is free. This is exactly the TCS500 measure. Charging wires
  matters: if only gates were charged, a single MAJ gate with many repeated entries would act as
  a threshold gate with arbitrarily large weights (by Goldmann, Hastad and Razborov such gates
  still define TC0 with one more layer, but the statement here does not rely on that theorem).
* Quantifiers. `main` follows the TCS500 formal version word for word: for all d ≥ 1, k ≥ 1 and
  M ≥ 1 there is an n such that every circuit of depth at most d computing f_n on all of
  {0,1}^n has more than M(n+1)^k gates and wires. The clause is monotone in d, k and M, so the
  restrictions d, k, M ≥ 1 could be dropped without changing its meaning, and M(n+1)^k ranges
  over bounds that dominate every polynomial, so this is the page's for every polynomial size
  bound. One n suffices: the same clause with infinitely many n is equivalent, because every
  f_n has a depth-3 circuit (a DNF: a layer of NOT gates, one AND gate per accepted input and an
  OR gate), so if all witnesses n for some (d, k, M) were at most N, then d' = max d 3 and M'
  larger than M and than the sizes of these DNF circuits for n ≤ N would leave no witness at all
  for (d', k, M'). The length n = 0 is never a witness (a circuit with no gates outputs the
  constant f_0).
* Not included: uniform versions of the classes, approximate or average-case computation, and
  other threshold bases (weighted threshold gates); the motivation on the page (the word problem
  of S5, constant-depth neural networks) is not part of the statement.
-/

namespace OMA.S_tc0_vs_nc1

/-- De Morgan formulas over the variables `x 0, ..., x (n - 1)`: a variable, a constant, the
negation of a formula, or the AND or the OR of two formulas. -/
inductive Formula (n : ℕ) : Type
  | var (i : Fin n)
  | const (b : Bool)
  | not (F : Formula n)
  | and (F G : Formula n)
  | or (F G : Formula n)

namespace Formula

variable {n : ℕ}

/-- The number of nodes of the formula tree (leaves and gates). -/
def size : Formula n → ℕ
  | var _ => 1
  | const _ => 1
  | not F => F.size + 1
  | and F G => F.size + G.size + 1
  | or F G => F.size + G.size + 1

/-- The value of the formula at the input `x`. -/
def eval (x : Fin n → Bool) : Formula n → Bool
  | var i => x i
  | const b => b
  | not F => !(F.eval x)
  | and F G => F.eval x && G.eval x
  | or F G => F.eval x || G.eval x

end Formula

/-- A wire that gate number `i` of a circuit with `n` input bits may read: an input bit, one of
the constants 0 and 1, or the output of one of the gates `0, ..., i - 1`. -/
inductive Wire (n i : ℕ) : Type
  | input (j : Fin n)
  | const (b : Bool)
  | gate (j : Fin i)

/-- Gate number `i` of a majority circuit with `n` input bits: NOT of one wire, or AND, OR or
MAJ of a list of wires (a wire may occur several times in the list). -/
inductive Gate (n i : ℕ) : Type
  | not (w : Wire n i)
  | and (ws : List (Wire n i))
  | or (ws : List (Wire n i))
  | maj (ws : List (Wire n i))

namespace Wire

variable {n i : ℕ}

/-- The value carried by a wire, given the input bits `x` and the values `v` of the gates
`0, ..., i - 1`. -/
def eval (x : Fin n → Bool) (v : Fin i → Bool) : Wire n i → Bool
  | input j => x j
  | const b => b
  | gate j => v j

/-- The depth of a wire, given the depths `v` of the gates `0, ..., i - 1`: inputs and
constants have depth 0. -/
def depth (v : Fin i → ℕ) : Wire n i → ℕ
  | input _ => 0
  | const _ => 0
  | gate j => v j

end Wire

namespace Gate

variable {n i : ℕ}

/-- The wires read by a gate, with repetitions. -/
def inputs : Gate n i → List (Wire n i)
  | not w => [w]
  | and ws => ws
  | or ws => ws
  | maj ws => ws

/-- The value of a gate, given the input bits `x` and the values `v` of the earlier gates. MAJ
is true exactly when strictly more than half of its entries are true (an even tie gives false). -/
def eval (x : Fin n → Bool) (v : Fin i → Bool) : Gate n i → Bool
  | not w => !(w.eval x v)
  | and ws => ws.all (Wire.eval x v)
  | or ws => ws.any (Wire.eval x v)
  | maj ws => decide (ws.length < 2 * ws.countP (Wire.eval x v))

end Gate

/-- A circuit of AND, OR, NOT and MAJ gates with `n` input bits and one output. Gate `i` reads
inputs, constants and the gates `0, ..., i - 1`; the output is any wire. -/
structure MajCircuit (n : ℕ) where
  /-- The number of gates. -/
  numGates : ℕ
  /-- The gates, in an order compatible with the wiring. -/
  gate : (i : Fin numGates) → Gate n i
  /-- The output wire: an input bit, a constant or a gate. -/
  output : Wire n numGates

namespace MajCircuit

variable {n : ℕ}

/-- The values, on input `x`, of the gates `0, ..., k - 1`. -/
def gateValues (C : MajCircuit n) (x : Fin n → Bool) :
    (k : ℕ) → k ≤ C.numGates → Fin k → Bool
  | 0, _ => fun j => j.elim0
  | k + 1, hk => fun j =>
    if hj : (j : ℕ) < k then
      -- one of the gates 0, ..., k - 1
      C.gateValues x k (Nat.le_of_succ_le hk) ⟨j, hj⟩
    else
      -- gate k, applied to the values of the earlier gates
      (C.gate ⟨k, hk⟩).eval x (C.gateValues x k (Nat.le_of_succ_le hk))

/-- The output of the circuit on input `x`. -/
def eval (C : MajCircuit n) (x : Fin n → Bool) : Bool :=
  C.output.eval x (C.gateValues x C.numGates le_rfl)

/-- The depths of the gates `0, ..., k - 1`: a gate has depth one more than the largest depth
of the wires it reads (inputs and constants have depth 0). -/
def gateDepths (C : MajCircuit n) : (k : ℕ) → k ≤ C.numGates → Fin k → ℕ
  | 0, _ => fun j => j.elim0
  | k + 1, hk => fun j =>
    if hj : (j : ℕ) < k then
      C.gateDepths k (Nat.le_of_succ_le hk) ⟨j, hj⟩
    else
      ((C.gate ⟨k, hk⟩).inputs.map
        (Wire.depth (C.gateDepths k (Nat.le_of_succ_le hk)))).foldr max 0 + 1

/-- The depth of the circuit: the maximum number of gates on a path that starts at an input
or a constant and ends at the output. -/
def depth (C : MajCircuit n) : ℕ :=
  C.output.depth (C.gateDepths C.numGates le_rfl)

/-- The size of the circuit: the number of gates plus the number of wires read by gates, each
occurrence of a repeated wire counted separately. -/
def size (C : MajCircuit n) : ℕ :=
  C.numGates + ∑ i, (C.gate i).inputs.length

end MajCircuit

/-- Nonuniform TC0 ≠ NC1, in the affirmative direction: some Boolean function family has
formulas of size at most A(n+1)^c at every length n (it is in NC1), yet for all d ≥ 1, k ≥ 1 and
M ≥ 1 some length n admits no circuit of AND, OR, NOT and MAJ gates of depth at most d and size
at most M(n+1)^k computing it (it is not in TC0). -/
theorem main :
    ∃ f : (n : ℕ) → (Fin n → Bool) → Bool,
      (∃ A c : ℕ, ∀ n, ∃ F : Formula n, F.size ≤ A * (n + 1) ^ c ∧ ∀ x, F.eval x = f n x) ∧
      ∀ d ≥ 1, ∀ k ≥ 1, ∀ M ≥ 1, ∃ n, ∀ C : MajCircuit n, C.depth ≤ d →
        (∀ x, C.eval x = f n x) → M * (n + 1) ^ k < C.size := by
  sorry

end OMA.S_tc0_vs_nc1

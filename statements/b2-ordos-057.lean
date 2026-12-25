import Mathlib

/-!
# Best Polynomial-Time Approximation for Restricted Santa Claus

Source: S.-W. Cheng and Y. Mao, Restricted max-min allocation: approximation and integrality gap,
ICALP 2019, https://arxiv.org/abs/1905.06084; listed as ORDOS-057 in ORdos Problems
(https://ordos-problems.github.io/, Approximation and Discrepancy).
Problem: https://lefttosolve.com/cs/p/b2-ordos-057
Credit: @happyc0der

The question, as the site states it: given players P, resources R, resource values v_r, and desire
sets R_p ⊆ R, find a polynomial-time algorithm that allocates every resource to at most one player
and maximizes, up to approximation, min_{p ∈ P} ∑_{r ∈ A_p ∩ R_p} v_r. The restricted case means
every acceptable resource has the same value v_r for all players who desire it; unacceptable
resources have value 0. Let OPT be the maximum possible minimum bundle value. Is there a constant
α < 4 and a polynomial-time α-approximation for all restricted instances?

`main` asserts the affirmative answer: there are a real constant α < 4 and one deterministic
polynomial-time algorithm that, on every restricted instance, outputs an allocation whose minimum
bundle value is at least OPT / α, that is, OPT ≤ α · (its minimum bundle value). A proof of
`¬ main` answers the question negatively; it would also prove P ≠ NP, since P = NP gives an exact
polynomial-time algorithm (α = 1).

Conventions (each one is the source's, or changes nothing):
* Players are `Fin (k + 1)`: at least one player (with none, the objective is vacuous). Resources
  are `Fin m`, m = 0 allowed. Resource r has the value `v r`, and player i desires r, that is
  r ∈ R_i, iff `D i r = true`. Player i values r at `v r` if it desires r and at 0 otherwise: this
  is the restricted case.
* Values are natural numbers, 0 allowed. The source allows non-negative reals, but the input of an
  algorithm is finite: values are rationals, and multiplying every value of a rational instance by
  the least common denominator (polynomial time) gives a natural-number instance with the same
  allocations and the same ratios. A resource of value 0 adds nothing to any bundle.
* An allocation is `σ : Fin m → Option (Fin (k + 1))`: resource r goes to player i if
  `σ r = some i` and to nobody if `σ r = none`, so every resource goes to at most one player, as
  the site states. (The source partitions all of R; since values are non-negative, handing the
  unallocated resources to anyone lowers no bundle, so OPT and the question are the same.)
* The bundle value of player i under σ (`bundleVal`) is the total value of the resources given
  to i that i desires, ∑_{r ∈ A_i ∩ R_i} v_r; a resource given to a player who does not desire it
  counts 0. `minVal σ` is the minimum of the bundle values over all players, and `OPT` is the
  maximum of `minVal σ` over the finitely many allocations (it is attained).
* The ratio is measured against OPT, as the site asks: OPT ≤ α · minVal σ, α real. (Cheng and Mao
  measure against the configuration LP value T*, and T* ≥ OPT, so their guarantee implies this
  one.) No α < 1 can work on an instance with OPT > 0, and α = 1 means an optimal allocation.
* The algorithm must output an allocation, not only estimate OPT. (Estimating OPT within a factor
  below 4 in polynomial time already follows from the existential integrality gap bounds below and
  approximate solutions of the configuration LP; the open question is to construct allocations.)
* Polynomial time: the algorithm is a function `g : List Bool → List Bool` computed by a Mathlib
  multi-stack Turing machine with finite stack alphabets and input and output alphabet `Bool`
  (`Turing.TM2ComputableInPolyTime`), within p(length of the input) steps on every bit string, for
  one fixed polynomial p. It starts with the input on its input stack and halts with exactly the
  output on its output stack. Deterministic multi-stack and multi-tape Turing machines simulate each
  other with polynomial overhead, so this is the usual notion. On strings that encode no instance
  the output is unconstrained (but the time bound still applies; well-formedness is checkable in
  linear time, so this changes nothing).
* Input encoding (`encodeInst`): 1^(k+1) 0, then 1^m 0, then the m values in resource order, each
  in self-delimiting binary (each bit b of `Nat.bits`, least significant bit first, no leading
  zeros, written as the pair 1 b, then a final 0), then the (k+1) · m desire bits `D i r`, player
  by player and resource by resource. Values are in binary, as for any polynomial-time algorithm
  (in unary, polynomial would mean pseudo-polynomial). The length is polynomially related to the
  usual size of an instance (numbers of players and resources and bit lengths of the values).
* Output encoding (`encodeAlloc`): for each resource r in order, 1^c 0, where c = 0 if r goes to
  nobody and c = i + 1 if r goes to player i. This code is uniquely decodable.

Status: open. The best polynomial-time guarantee is 4 + δ for every fixed δ > 0 (Cheng and Mao,
this source, Theorem 1, in time poly(m, n) · n^poly(1/δ)). The configuration LP has integrality
gap at most 3 + 21/26 (Cheng and Mao, Theorem 2), at most 53/15 (P. Haxell and T. Szabó,
SODA 2023, Theorem 1.1) and at most 3.4 (K. Boehmer and C.-C. Huang, arXiv 2611.15392, 2026),
but these bounds are non-constructive and give no polynomial-time algorithm for an allocation.
Approximating within a factor below 2 is NP-hard (Bezáková and Dani), so unless P = NP any α
witnessing `main` satisfies 2 ≤ α < 4.
-/

namespace OMA.S_b2_ordos_057

/-- An instance of restricted max-min allocation (restricted Santa Claus). -/
structure Inst where
  /-- The players are `0, …, k`: there are `k + 1 ≥ 1` of them. -/
  k : ℕ
  /-- The resources are `0, …, m - 1`. -/
  m : ℕ
  /-- The value `v r` of resource `r`, the same for every player who desires it. -/
  v : Fin m → ℕ
  /-- The desire sets: `D i r = true` iff player `i` desires resource `r`. -/
  D : Fin (k + 1) → Fin m → Bool

/-- An allocation: resource `r` goes to player `i` if `σ r = some i` and to nobody if
`σ r = none`, so each resource goes to at most one player. -/
abbrev Alloc (I : Inst) : Type := Fin I.m → Option (Fin (I.k + 1))

/-- The value of player `i`'s bundle under `σ`: the total value of the resources that `σ` gives
to `i` and that `i` desires. -/
def bundleVal (I : Inst) (σ : Alloc I) (i : Fin (I.k + 1)) : ℕ :=
  ∑ r, if σ r = some i ∧ I.D i r = true then I.v r else 0

/-- The minimum bundle value of `σ`, over all players. -/
def minVal (I : Inst) (σ : Alloc I) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (bundleVal I σ)

/-- `OPT`: the maximum possible minimum bundle value, over all allocations. -/
def OPT (I : Inst) : ℕ :=
  Finset.univ.sup (minVal I)

/-- A natural number in self-delimiting binary: each bit `b` of `Nat.bits` (least significant
first, no leading zeros, no bits at all for `0`) is written as `true, b`, then a final `false`. -/
def encodeNat (a : ℕ) : List Bool :=
  (Nat.bits a).flatMap (fun b => [true, b]) ++ [false]

/-- The input word of an instance: `1^(k+1) 0 1^m 0`, the values in resource order in
self-delimiting binary, then the desire bits `D i r` player by player. -/
def encodeInst (I : Inst) : List Bool :=
  List.replicate (I.k + 1) true ++ [false] ++ List.replicate I.m true ++ [false] ++
    (List.ofFn fun r => encodeNat (I.v r)).flatten ++
    (List.ofFn fun i => List.ofFn (I.D i)).flatten

/-- The code of the recipient of a resource: `0` for nobody, `i + 1` for player `i`. -/
def recipientCode {c : ℕ} : Option (Fin c) → ℕ
  | none => 0
  | some i => i.val + 1

/-- The output word of an allocation: for each resource in order, its recipient code in unary
followed by `false`. -/
def encodeAlloc (I : Inst) (σ : Alloc I) : List Bool :=
  (List.ofFn fun r => List.replicate (recipientCode (σ r)) true ++ [false]).flatten

/-- `g` is computable in deterministic polynomial time: a Mathlib multi-stack Turing machine with
finite stack alphabets and input and output alphabet `Bool` outputs `g x` on every input `x`
within `p` (length of `x`) steps, for a fixed polynomial `p`. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ s, Finite (machine.tm.Γ s)

/-- The affirmative answer to ORDOS-057: for some constant `α < 4`, one polynomial-time algorithm
outputs, on every restricted instance, an allocation `σ` with `OPT ≤ α · minVal σ`. A proof of the
negation answers the question negatively. -/
theorem main :
    ∃ (α : ℝ) (g : List Bool → List Bool), α < 4 ∧ PolyTimeFun g ∧
      ∀ I : Inst, ∃ σ : Alloc I, g (encodeInst I) = encodeAlloc I σ ∧
        (OPT I : ℝ) ≤ α * (minVal I σ : ℝ) := by
  sorry

end OMA.S_b2_ordos_057

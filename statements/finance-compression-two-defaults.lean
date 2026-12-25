import Mathlib

/-!
# Can portfolio compression leaving at most two defaulting banks be decided in polynomial time?

Source: https://arxiv.org/abs/2603.27155 (G. Csáji, R.-I. Mateiu, A. Popa, I. Schlotter, Optimal Portfolio
Compression for Priority-Proportional Clearing with Defaulting Costs, 2026), Sections 2, 5, 8 and Appendix D.
Credit: @happyc0der

Source claim (Section 8, Summary and Future Directions): Another intriguing question is whether the algorithm
in Theorem 6 can be extended for finding compressions where we aim to ensure that at most two banks default?
What about larger constant values? Here Theorem 6 states: Given a financial market M, one can decide in
polynomial time whether M admits a compression C such that M - C admits a priority-proportional clearing
vector p with |D_{M-C}(p)| ≤ 1, where D_{M-C}(p) is the set of banks defaulting under p.

Problem page: Is there a polynomial-time algorithm that, given a market, decides whether some compression C
makes the market with liabilities L - C have a clearing vector with at most two defaulting banks? What counts
as a solution: a polynomial-time algorithm, or an NP-hardness proof (answers no assuming P ≠ NP).

Model (Section 2 of the paper):
- A market has banks `Fin n`, liabilities `L i j` (bank `i` owes bank `j`), endowments `e i`, default-cost
  factors `α i`, `β i` and, for every bank, an ordered partition of its creditors into priority groups. All
  numbers are rational. The standing assumptions are `Market.Valid`: `L ≥ 0`, `L i i = 0`, `e ≥ 0` (the paper
  assumes nonnegative endowments outside its Section 3) and `0 ≤ α i ≤ 1`, `0 ≤ β i ≤ 1`.
- Priority groups are given by ranks: creditor `j` of bank `i` lies in the group with index `prio i j`, and
  groups with smaller index are paid first. Every rank function gives an ordered partition of the creditors
  (unused indices give empty groups, which change nothing) and every ordered partition arises this way. The
  ranks of banks `j` with `L i j = 0`, and of `j = i`, carry zero liability and play no role.
- With `E_nondef = e i + Σ_j p j i` and `E_def = α i * e i + β i * Σ_j p j i`, a priority-proportional clearing
  vector for liabilities `L` is a real matrix `p` with `0 ≤ p i j ≤ L i j` such that every bank `i` is either
  solvent (`Σ_j L i j ≤ E_nondef`, and then `p i j = L i j` for all `j`) or defaulting (`E_nondef < Σ_j L i j`,
  and then, for a creditor `j` whose group has index `ℓ`, with `B` the liabilities of `i` to the groups before
  `ℓ` and `G` those to group `ℓ`: `p i j = L i j` if `B + G ≤ E_def`, `p i j = L i j / G * (E_def - B)` if
  `B ≤ E_def < B + G`, and `p i j = 0` otherwise). This is the three-case formula of Section 2, with
  `B = owedBefore`, `G = owedGroup` and the cases in `defaultPayment`.
- A compression is a real matrix `C` with `0 ≤ C i j ≤ L i j` and `Σ_j C j i = Σ_j C i j` for every bank `i`.
  The market `M - C` has liabilities `L - C` and the same `e`, `α`, `β` and priority groups, as in Appendix D of
  the paper. A creditor whose liability drops to zero receives nothing and adds nothing to any group sum, so
  this is the same as keeping the order among the remaining creditors, as the problem page says.
- `AtMostTwoDefaults M`: some compression `C` and some priority-proportional clearing vector `p` of `M - C`
  leave at most two banks defaulting, i.e. every bank outside some set `D` with `D.card ≤ 2` is solvent. As in
  the paper, the clearing vector is quantified existentially (with default costs there can be several).

Complexity, in the style of statements/e-mdt-complexity.lean: polynomial time is Mathlib's
`Turing.TM2ComputableInPolyTime`; a market is written in binary with injective prefix-free codes (`encMarket`:
`n`, the rows of `L`, then `e`, `α`, `β`, then the rows of `prio`; a rational is its reduced numerator and
denominator), so input length is bit size. `InP`: some `f : Market → Bool` computable in polynomial time agrees
with `AtMostTwoDefaults` on every valid market. `NPHard`: every language with a polynomial-time verifier and
polynomially bounded witnesses has a polynomial-time many-one reduction to `AtMostTwoDefaults` on valid markets.

Direction: `main` states `InP ∨ NPHard`, the two outcomes the problem page accepts. A proof through `InP`
answers the question yes (Theorem 6 extends to two defaults); a proof through `NPHard` answers it no, assuming
P ≠ NP. A disproof of `main` would show that the problem is neither in P nor NP-hard, which would imply P ≠ NP
(the problem has both yes- and no-instances, so it is NP-hard if P = NP).

Known (paper): polynomial for at most one default (Theorem 6, proved in Appendix D); NP-hard when the bound on
the number of defaults is part of the input (Theorems 3 and 4, already for proportional clearing, the case of
a single priority group per bank), and deciding whether a given bank can be saved is NP-hard (Theorem 4).
-/

namespace OMA.S_finance_compression_two_defaults

/-- A financial market with priority lists: banks `Fin n`, liabilities `L i j` (bank `i` owes bank `j`),
endowments `e`, default-cost factors `α` and `β`, and priority ranks: creditor `j` of bank `i` is in the
priority group with index `prio i j` (smaller index paid first). All data are rational. -/
structure Market where
  n : ℕ
  L : Fin n → Fin n → ℚ
  e : Fin n → ℚ
  α : Fin n → ℚ
  β : Fin n → ℚ
  prio : Fin n → Fin n → ℕ

/-- The standing assumptions of the paper: nonnegative liabilities, no self-liabilities, nonnegative
endowments, and default-cost factors in `[0, 1]`. -/
def Market.Valid (M : Market) : Prop :=
  (∀ i j, 0 ≤ M.L i j) ∧ (∀ i, M.L i i = 0) ∧ (∀ i, 0 ≤ M.e i) ∧
    (∀ i, 0 ≤ M.α i ∧ M.α i ≤ 1) ∧ (∀ i, 0 ≤ M.β i ∧ M.β i ≤ 1)

/-- Liabilities of bank `i` towards the creditors in priority groups before the group of `j`. -/
def owedBefore {n : ℕ} (prio : Fin n → Fin n → ℕ) (L : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => prio i k < prio i j), L i k

/-- Liabilities of bank `i` towards the priority group of `j`. -/
def owedGroup {n : ℕ} (prio : Fin n → Fin n → ℕ) (L : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => prio i k = prio i j), L i k

/-- Payment of a defaulting bank `i` with available funds `E` to creditor `j`: earlier groups in full, the
current group proportionally to the liabilities, later groups nothing (three-case formula of Section 2). -/
noncomputable def defaultPayment {n : ℕ} (prio : Fin n → Fin n → ℕ) (L : Fin n → Fin n → ℝ)
    (E : ℝ) (i j : Fin n) : ℝ :=
  if owedBefore prio L i j + owedGroup prio L i j ≤ E then L i j
  else if owedBefore prio L i j ≤ E then
    L i j / owedGroup prio L i j * (E - owedBefore prio L i j)
  else 0

/-- `p` is a priority-proportional clearing vector for liabilities `L`, endowments `e`, default-cost
factors `α`, `β` and priority ranks `prio`: each bank is solvent and pays in full, or defaults and pays
`α i * e i + β i * (incoming payments)` down its priority groups. -/
def IsClearing {n : ℕ} (L : Fin n → Fin n → ℝ) (e α β : Fin n → ℝ)
    (prio : Fin n → Fin n → ℕ) (p : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j ∧ p i j ≤ L i j) ∧
    ∀ i, (∑ j, L i j ≤ e i + ∑ j, p j i ∧ ∀ j, p i j = L i j) ∨
      (e i + ∑ j, p j i < ∑ j, L i j ∧
        ∀ j, p i j = defaultPayment prio L (α i * e i + β i * ∑ k, p k i) i j)

/-- A compression of `M`: a real matrix `C` with `0 ≤ C ≤ L` and equal incoming and outgoing sums at every
bank. -/
def IsCompression (M : Market) (C : Fin M.n → Fin M.n → ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j ∧ C i j ≤ (M.L i j : ℝ)) ∧ ∀ i, ∑ j, C j i = ∑ j, C i j

/-- Some compression `C` of `M` and some priority-proportional clearing vector `p` of the market `M - C`
leave at most two banks defaulting: every bank outside a set `D` of at most two banks is solvent. -/
def AtMostTwoDefaults (M : Market) : Prop :=
  ∃ C p : Fin M.n → Fin M.n → ℝ, IsCompression M C ∧
    IsClearing (fun i j => (M.L i j : ℝ) - C i j) (fun i => (M.e i : ℝ)) (fun i => (M.α i : ℝ))
      (fun i => (M.β i : ℝ)) M.prio p ∧
    ∃ D : Finset (Fin M.n), D.card ≤ 2 ∧
      ∀ i, i ∉ D → ∑ j, ((M.L i j : ℝ) - C i j) ≤ (M.e i : ℝ) + ∑ j, p j i

/-- Prefix-free self-delimiting framing of a bitstring: each bit `b` becomes `[true, b]`, then `false`. -/
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  frame ((Nat.digits 2 n).map (fun d => d == 1))

/-- Prefix-free binary encoding of an integer (sign bit, then the absolute value). -/
def encInt (z : ℤ) : List Bool :=
  decide (0 ≤ z) :: encNat z.natAbs

/-- Prefix-free binary encoding of a rational number (reduced numerator and denominator). -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Prefix-free encoding of a list, given a prefix-free encoding of its elements. -/
def encList {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (fun x => true :: e x) ++ [false]

/-- Encoding of a vector indexed by `Fin n`. -/
def encVec {α : Type} (e : α → List Bool) {n : ℕ} (v : Fin n → α) : List Bool :=
  encList e (List.ofFn v)

/-- Encoding of a square matrix indexed by `Fin n`, row by row. -/
def encMat {α : Type} (e : α → List Bool) {n : ℕ} (A : Fin n → Fin n → α) : List Bool :=
  encList (fun r : Fin n → α => encVec e r) (List.ofFn A)

/-- Binary encoding of a market. -/
def encMarket (M : Market) : List Bool :=
  encNat M.n ++ encMat encRat M.L ++ encVec encRat M.e ++ encVec encRat M.α ++
    encVec encRat M.β ++ encMat encNat M.prio

/-- Binary encoding of a pair of bitstrings (framed first component, then the second). -/
def encPair (p : List Bool × List Bool) : List Bool :=
  frame p.1 ++ p.2

/-- Binary encoding of a Boolean value. -/
def encBool (b : Bool) : List Bool := [b]

/-- Deciding `AtMostTwoDefaults` on valid markets is in P. -/
def InP : Prop :=
  ∃ f : Market → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encMarket encBool f) ∧
    ∀ M : Market, M.Valid → (f M = true ↔ AtMostTwoDefaults M)

/-- A language of bitstrings is in NP: a polynomial-time verifier accepts some witness of polynomially
bounded length exactly for its members. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

/-- Deciding `AtMostTwoDefaults` on valid markets is NP-hard under polynomial-time many-one reductions. -/
def NPHard : Prop :=
  ∀ L : List Bool → Prop, InNP L →
    ∃ f : List Bool → Market,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encMarket f) ∧
      ∀ x : List Bool, (f x).Valid ∧ (L x ↔ AtMostTwoDefaults (f x))

/-- Open (Section 8 of arXiv:2603.27155): deciding whether some compression leaves at most two defaulting
banks under priority-proportional clearing is in P (Theorem 6 extends to two defaults) or NP-hard. -/
theorem main : InP ∨ NPHard := by
  sorry

end OMA.S_finance_compression_two_defaults

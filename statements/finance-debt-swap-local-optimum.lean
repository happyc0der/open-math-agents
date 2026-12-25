import Mathlib

/-!
# Can Pareto-improving debt swaps be driven to a local optimum in polynomial time?

Source: https://arxiv.org/abs/2302.11250 (H. Froese, M. Hoefer, L. Wilhelmi, Dynamic Debt
Swapping in Financial Networks, v2 of 29 Jan 2026: the Open Problem stated right after
Theorem 4.13 in Section 4, with the model of Section 2 and the SemiSwap problem defined at the
start of Section 4)
Credit: @happyc0der

The claim. Open Problem (after Theorem 4.13): Can the SemiSwap problem for financial networks
with edge-ranking rules be solved in polynomial time? Section 4 defines SemiSwap: given an
initial financial network, the goal is to find a small number of semi-positive debt swaps to
reach a local optimum, i.e. a network structure without semi-positive swaps. In the wording of
the Left to Solve problem page: numbers are written in binary; is there a polynomial-time
algorithm that, given a financial network, outputs a finite (possibly empty) sequence of
semi-positive swaps, applied one after another, ending in a network that admits no
semi-positive swap?

The definitions, as in Section 2 of the paper.
* A financial network is a directed multigraph without loops on a finite set of banks. Each
  edge e is a debt of the debtor de(e) to the creditor cr(e) with liability l_e, a positive
  integer. Each bank v has external assets in the natural numbers.
* Edge-ranking rule: each bank v orders its outgoing edges by a permutation and, with
  available assets b_v, pays them in this order, each in full before the next, until money or
  debts run out. The available assets satisfy b_v = (external assets of v) + the sum of the
  payments on the edges into v. The clearing state is the coordinatewise largest such
  (feasible) vector of assets; it exists and is unique.
* Debt swap (Definition 2.1): two edges e1 = (u1, v1), e2 = (u2, v2) with equal liabilities
  and u1, u2, v1, v2 pairwise distinct exchange their creditors (cr(e1) := v2, cr(e2) := v1);
  each edge keeps its debtor, its liability and its place in its debtor's ranking.
* Semi-positive (Definition 2.3 (2)): with a the clearing state before the swap and a' the
  clearing state after it, a'(v1) ≥ a(v1) and a'(v2) ≥ a(v2), and exactly one of the two
  inequalities is strict.

Known (from the paper): every semi-positive swap is a Pareto improvement for all banks
(Theorem 3.11), so every sequence of semi-positive swaps is finite and some local optimum is
always reachable; polynomial-time algorithms exist when every swap must strictly improve one
fixed bank (Theorem 4.6) and under the sufficient-residual and bounded active in-degree
conditions of Theorem 4.13. The general question is open.

Direction. `main` asserts the affirmative answer: a deterministic polynomial-time algorithm
exists. A Lean disproof of `main` would show that no polynomial-time algorithm exists at all
(for example, because some networks need exponentially long sequences). A conditional negative
answer such as PLS-hardness, which the problem page also accepts as a solution, cannot be
expressed here and does not by itself refute `main`.

Modelling choices.
* Networks. A `Network` is a list `ext` of external assets and a list `debts` of debts
  (debtor, creditor, liability). The banks are 0, 1, ..., n - 1 with n the length of `ext`, and
  bank v has external assets `ext[v]`. Repeated debts between the same two banks are allowed
  (multigraph). `Network.Valid` says that every debtor and creditor is a bank, that no debt
  is a loop, and that every liability is positive; `main` quantifies over valid networks only.
* Rankings. The edge-ranking of a bank u is the order in which its debts appear in the list
  `debts`. Every family of rankings arises this way (list each bank's debts in its order), and
  every list defines one.
* Payments. With assets a, the payment on the debt at position i, of debtor u, is
  min (l_i) (a u - L) where L is the sum of the liabilities of the debts of u listed before
  position i and the subtraction is truncated at 0. This is exactly the edge-ranking payment.
* Assets are natural numbers. The paper takes asset vectors in the nonnegative reals. With
  integer data nothing changes: iterating the monotone map b ↦ (external assets + incoming
  payments) from the vector x_v + (sum of the liabilities into v) keeps integer values,
  decreases, and stops after finitely many steps at a fixed point that dominates every real
  fixed point (each real fixed point lies below the start vector and the map is monotone).
  So the real clearing state is integral and equals the greatest natural-number solution used
  here. (This was checked in Lean while testing this statement: `IsClearing a` holds iff the
  real vector a is feasible for the real payment rule min (l, max 0 (b u - L)) and dominates
  every real feasible vector.)
* Solutions are functions from ℕ to ℕ; `IsSolution` imposes the fixed-point equation at every
  natural number, which for a valid network forces the value 0 at numbers that are not banks.
  `IsClearing a` says a is a solution and every solution is at most a at every natural number
  (in particular at every bank), i.e. a is the coordinatewise largest solution, the clearing
  state. (Its existence and uniqueness for every network were checked in Lean while testing
  this statement.)
* Swaps. `swap N i j` exchanges the creditors of the debts at positions i and j and changes
  nothing else, so positions, debtors, liabilities and hence all rankings are kept, as in
  Definition 2.1. `SwapOK` asks for equal liabilities and four pairwise distinct banks
  (debtors and creditors of the two debts).
* `SemiPositive N i j` is Definition 2.3 (2): the swap is allowed, and for the clearing states
  a of N and a' of `swap N i j`, at the two creditors before the swap, both values weakly
  increase and exactly one strictly increases. A local optimum is a network with no
  semi-positive swap.
* Output. A sequence of swaps is a list of pairs of positions in the debt list (positions do
  not change under swaps). `ReachesLocalOptimum N s` says that the swaps of s, applied one
  after another starting from N, are each semi-positive in the network current at that step,
  and that the final network is a local optimum. The empty sequence is allowed.
* Algorithm. Mathlib's deterministic multi-stack Turing machines
  (`Turing.TM2ComputableInPolyTime`) over the finite alphabet `Computability.Γ'`, running in
  time polynomial in the length of the encoded input.
* Encoding. Every number is written in binary (`Computability.encodeNat`) followed by a comma
  symbol. A network is encoded as its external assets in order, then a bracket symbol, then
  debtor, creditor and liability of each debt in list order. A swap sequence is encoded as the
  concatenation of its position numbers. Both encodings are injective (checked in Lean while
  testing this statement), and the length of a
  network code is polynomially related to the usual binary input size (numbers of banks and
  debts plus the bit lengths of all assets and liabilities), so this is the usual notion of a
  polynomial-time algorithm with numbers in binary.
* Not included: proportional or other monotone allocation rules, the v-improving variant
  SemiSwap(v), arbitrary (not semi-positive) swaps, global optimization, and negative answers
  such as PLS-hardness.
-/

namespace OMA.S_finance_debt_swap_local_optimum

/-- A debt contract: the debtor bank owes the amount `liability` to the creditor bank. -/
structure Debt where
  /-- the bank that owes the debt -/
  debtor : ℕ
  /-- the bank that is owed the debt -/
  creditor : ℕ
  /-- the amount owed -/
  liability : ℕ

/-- A financial network with edge-ranking payment rules. The banks are 0, ..., n - 1 where n
is the length of `ext`; the edge-ranking of each bank is the order of its debts in `debts`. -/
structure Network where
  /-- external assets of the banks 0, ..., n - 1 -/
  ext : List ℕ
  /-- the debts; the order of a bank's debts in this list is its payment ranking -/
  debts : List Debt

namespace Network

variable (N : Network)

/-- Every debtor and creditor is one of the banks, no debt is a loop, and every liability is
positive. -/
def Valid : Prop :=
  ∀ d ∈ N.debts, d.debtor < N.ext.length ∧ d.creditor < N.ext.length ∧
    d.debtor ≠ d.creditor ∧ 0 < d.liability

/-- Edge-ranking payment on the debt at position i when the banks hold assets a: its debtor
first pays in full the debts listed before it, then pays this one as far as the remaining
assets allow (truncated subtraction). -/
def pay (a : ℕ → ℕ) (i : Fin N.debts.length) : ℕ :=
  min N.debts[i].liability
    (a N.debts[i].debtor -
      ∑ j : Fin N.debts.length with j < i ∧ N.debts[j].debtor = N.debts[i].debtor,
        N.debts[j].liability)

/-- a is a feasible asset vector: the assets of each bank are its external assets plus the
payments on the debts it is owed (external assets are 0 beyond the listed banks). -/
def IsSolution (a : ℕ → ℕ) : Prop :=
  ∀ v : ℕ, a v = N.ext.getD v 0 +
    ∑ i : Fin N.debts.length with N.debts[i].creditor = v, N.pay a i

/-- a is the clearing state: the coordinatewise largest feasible asset vector. -/
def IsClearing (a : ℕ → ℕ) : Prop :=
  N.IsSolution a ∧ ∀ b : ℕ → ℕ, N.IsSolution b → ∀ v, b v ≤ a v

/-- The debt swap of the debts at positions i and j: their creditors are exchanged; positions,
debtors and liabilities (hence all rankings) stay the same. -/
def swap (i j : Fin N.debts.length) : Network where
  ext := N.ext
  debts := (N.debts.set i { N.debts[i] with creditor := N.debts[j].creditor }).set j
    { N.debts[j] with creditor := N.debts[i].creditor }

/-- The debts at positions i and j may be swapped: equal liabilities, and their two debtors and
two creditors are four pairwise distinct banks. -/
def SwapOK (i j : Fin N.debts.length) : Prop :=
  N.debts[i].liability = N.debts[j].liability ∧
    [N.debts[i].debtor, N.debts[j].debtor, N.debts[i].creditor, N.debts[j].creditor].Nodup

/-- Definition 2.3 (2): the swap is semi-positive if, comparing the clearing state a before
the swap with the clearing state a' after it, neither creditor (taken before the swap) loses
assets and exactly one of them strictly gains. -/
def SemiPositive (i j : Fin N.debts.length) : Prop :=
  N.SwapOK i j ∧
    ∃ a a' : ℕ → ℕ, N.IsClearing a ∧ (N.swap i j).IsClearing a' ∧
      a N.debts[i].creditor ≤ a' N.debts[i].creditor ∧
      a N.debts[j].creditor ≤ a' N.debts[j].creditor ∧
      Xor (a N.debts[i].creditor < a' N.debts[i].creditor)
        (a N.debts[j].creditor < a' N.debts[j].creditor)

/-- A local optimum: no semi-positive swap exists. -/
def IsLocalOptimum : Prop :=
  ∀ i j : Fin N.debts.length, ¬ N.SemiPositive i j

end Network

/-- Applying the swaps of the list (pairs of debt positions) one after another, each one is
semi-positive in the network current at its step, and the final network is a local optimum. -/
def ReachesLocalOptimum : Network → List (ℕ × ℕ) → Prop
  | N, [] => N.IsLocalOptimum
  | N, p :: s => ∃ (hi : p.1 < N.debts.length) (hj : p.2 < N.debts.length),
      N.SemiPositive ⟨p.1, hi⟩ ⟨p.2, hj⟩ ∧ ReachesLocalOptimum (N.swap ⟨p.1, hi⟩ ⟨p.2, hj⟩) s

/-- One natural number in binary, followed by a separator symbol (the separator also
delimits the number zero, whose binary code is empty). -/
def encodeNumber (n : ℕ) : List Computability.Γ' :=
  (Computability.encodeNat n).map Computability.Γ'.bit ++ [.comma]

/-- A debt is encoded as its debtor, creditor and liability. -/
def encodeDebt (d : Debt) : List Computability.Γ' :=
  encodeNumber d.debtor ++ encodeNumber d.creditor ++ encodeNumber d.liability

/-- A network is encoded as its external assets, a bracket symbol, then its debts in order. -/
def encodeNetwork (N : Network) : List Computability.Γ' :=
  N.ext.flatMap encodeNumber ++ Computability.Γ'.bra :: N.debts.flatMap encodeDebt

/-- A swap sequence is encoded as the positions of its swaps, in order. -/
def encodeSwaps (s : List (ℕ × ℕ)) : List Computability.Γ' :=
  s.flatMap fun p => encodeNumber p.1 ++ encodeNumber p.2

/-- The Open Problem after Theorem 4.13 of Froese, Hoefer and Wilhelmi, affirmative direction:
some deterministic polynomial-time Turing machine maps every financial network with
edge-ranking rules (numbers in binary) to a sequence of swaps, each semi-positive in the
network current at its step, after which no semi-positive swap remains. -/
theorem main :
    ∃ solve : Network → List (ℕ × ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodeNetwork encodeSwaps solve) ∧
        ∀ N : Network, N.Valid → ReachesLocalOptimum N (solve N) := by
  sorry

end OMA.S_finance_debt_swap_local_optimum

import Mathlib

/-!
# Polynomial-time recognition of McKelvey uncovered assignments in house allocation

Source: https://arxiv.org/abs/2602.14816 (F. Brandt, H. Chen, C. Dong, P. Lederer and
A. Schlenga, Majoritarian Assignment Rules, AAMAS 2026; Sections 2, 3 and 4.2, Remark 5)
Problem: https://lefttosolve.com/p/mckelvey-uncovered-assignment-membership-complexity
Credit: @happyc0der

The question, as the site states it: Is there a constant c ≥ 1 and a deterministic algorithm
that, given n ≥ 1, a preference profile P and an assignment μ, decides whether μ ∈ UC(P) in time
at most (n+1)^c? Alternatively, prove that deciding membership in UC(P) is coNP-hard. What counts
as a solution: a polynomial-time membership algorithm, or a coNP-hardness proof.

The source, Remark 5: the two interesting questions are (i) whether, given a profile, one can
efficiently find an uncovered assignment, and (ii) whether, given a profile and an assignment,
the assignment is uncovered. The computational complexity of both problems remains open. This
file states question (ii).

Definitions (source and site): there are n agents and n houses; each agent x has a strict linear
order ≻ₓ on the houses (input as an ordered list); M is the set of the n! assignments (bijections
from agents to houses). N(α ≻ β) is the set of agents x with α(x) ≠ β(x) and α(x) ≻ₓ β(x), and
α ≻_M β (α strictly majority-dominates β) iff |N(α ≻ β)| > |N(β ≻ α)|. An assignment λ
McKelvey-covers μ iff (1) λ ≻_M μ, (2) for every η, μ ≻_M η implies λ ≻_M η (Bordes), and
(3) for every η, η ≻_M λ implies η ≻_M μ (Gillies). UC(P) is the set of assignments that no
assignment McKelvey-covers.

`main` asserts `InP ∨ CoNPHard`: membership in UC(P) is decidable in polynomial time, or it is
coNP-hard. A proof of `main`, by either disjunct, is a solution in the site's sense; a proof of
`¬ main` shows that both alternatives fail. (Such a proof would also give P ≠ NP: μ ∈ UC(P) iff
for every assignment λ, either λ ≻_M μ fails or some assignment η violates clause (2) or (3),
and each of these checks takes polynomial time; so membership lies in Π₂ᵖ, and P = NP would put
it in P.)

Modelling choices (each is the source's convention or changes nothing):
* An instance is a pair `(prefs, mu)` of lists of natural numbers, n := prefs.length. Agents are
  `Fin n`; houses are the numbers 0, …, n - 1 (the site writes 1, …, n and the source a, b, c,
  …: a relabelling). prefs[x] is agent x's ranking, most preferred house first, as in the
  source's profiles (1 : a, b, c means a ≻₁ b ≻₁ c); mu[x] is the house of agent x under μ.
  (The site does not fix the direction of the lists; reading them least preferred first would
  only reverse each list, a polynomial-time recoding, so neither `InP` nor `CoNPHard` changes.)
* `Valid`: n ≥ 1, every ranking lists each house 0, …, n - 1 exactly once (a strict linear
  order), and mu lists each house exactly once (a bijection). The decision problem is the promise
  problem on valid instances: `InP` asks for correct answers on valid instances only, and the
  reductions in `CoNPHard` must output valid instances.
* `rank I x h` is the position of h in prefs[x], so agent x strictly prefers a to b iff
  `rank I x a < rank I x b`. `cnt I α β` = |N(α ≻ β)|, keeping the source's clause α(x) ≠ β(x)
  (implied by the strict preference). `Beats I α β` is α ≻_M β. Comparing these strict counts is
  the same as comparing the source's weak sets N(α, β) = {x | α(x) ≻ₓ β(x) or α(x) = β(x)},
  since an agent with α(x) = β(x) lies in both.
* The assignments λ and η range over the permutations σ of `Fin n`, agent x receiving house σ x
  (as a natural number): these are exactly the bijections from agents to houses, and on a valid
  instance μ is one of them. The source says every third assignment η; allowing η = λ or η = μ
  changes nothing, since both covering clauses are vacuous there (≻_M is irreflexive and
  asymmetric).
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` (deterministic multi-stack Turing
  machines, step count bounded by a polynomial in the input length; they simulate and are
  simulated by multi-tape Turing machines and log-cost RAMs with polynomial overhead), on
  prefix-free binary codes: natural numbers in binary (`encNat`), lists with a continuation bit
  before each element (`encList`). On a valid instance the code length L satisfies
  n² ≤ L ≤ C n² log₂(n + 1) + C, so a polynomial in L is at most (n+1)^c for a constant c, and
  (n+1)^c is at most a polynomial in L: this is the site's time bound (n+1)^c. Validity is
  checkable in polynomial time, so the time bound also demanded on codes of invalid instances
  changes nothing.
* coNP-hard means hard under polynomial-time many-one (Karp) reductions, the standard notion. NP
  is defined by polynomial-time verifiers with polynomially bounded witnesses (`InNP`) and coNP
  by complements (`InCoNP`); `CoNPHard` says every coNP language over `Bool` reduces to the valid
  instances with μ ∈ UC(P). The definitions of `InP`, `InNP` and the codes follow the merged
  statements e-mdt-complexity and e-disk-graph-clique; `InCoNP` follows mo-218156.

Status: open (the source, Remark 5 and Section 5).
-/

namespace OMA.S_mckelvey_uncovered_assignment_membership_complexity

/-- An instance `(prefs, mu)`: with `n := prefs.length`, agent `x` (for `x < n`) ranks the
houses as the list `prefs[x]`, most preferred first, and `mu[x]` is the house that agent `x`
receives under the assignment `μ` to be tested. Houses are the numbers `0, …, n - 1`. -/
abbrev Instance : Type := List (List ℕ) × List ℕ

/-- A valid instance: at least one agent; every ranking lists each house `0, …, n - 1` exactly
once (a strict linear order on the houses); `mu` lists each house exactly once (a bijection from
agents to houses). -/
def Valid (I : Instance) : Prop :=
  1 ≤ I.1.length ∧ (∀ l ∈ I.1, l.Perm (List.range I.1.length)) ∧
    I.2.Perm (List.range I.1.length)

/-- The agents of an instance: `Fin n`, agent `x` owning the `x`-th ranking. -/
abbrev Agent (I : Instance) : Type := Fin I.1.length

/-- The position of house `h` in agent `x`'s ranking (`0` = most preferred). Agent `x` strictly
prefers house `a` to house `b` iff `rank I x a < rank I x b`. -/
def rank (I : Instance) (x : Agent I) (h : ℕ) : ℕ := (I.1.get x).idxOf h

/-- `cnt I α β = |N(α ≻ β)|`: the number of agents `x` with `α x ≠ β x` who strictly prefer the
house `α x` to the house `β x`. Assignments are given as maps from agents to houses. -/
def cnt (I : Instance) (α β : Agent I → ℕ) : ℕ :=
  (Finset.univ.filter fun x => α x ≠ β x ∧ rank I x (α x) < rank I x (β x)).card

/-- Strict majority dominance `α ≻_M β`: strictly more agents strictly prefer `α` to `β` than
`β` to `α`. -/
def Beats (I : Instance) (α β : Agent I → ℕ) : Prop := cnt I β α < cnt I α β

/-- The assignment given by a permutation `σ` of the agents: agent `x` receives house `σ x`.
These are exactly the bijections from agents to houses. -/
def house (I : Instance) (σ : Equiv.Perm (Agent I)) : Agent I → ℕ := fun x => (σ x : ℕ)

/-- The assignment `μ` of the instance: agent `x` receives house `mu[x]`. -/
def mu (I : Instance) : Agent I → ℕ := fun x => I.2.getD x 0

/-- `l` McKelvey-covers `m`: `l ≻_M m`, every assignment that `m` beats is beaten by `l`
(Bordes), and every assignment that beats `l` beats `m` (Gillies). -/
def Covers (I : Instance) (l m : Agent I → ℕ) : Prop :=
  Beats I l m ∧
    (∀ η : Equiv.Perm (Agent I), Beats I m (house I η) → Beats I l (house I η)) ∧
    (∀ η : Equiv.Perm (Agent I), Beats I (house I η) l → Beats I (house I η) m)

/-- `μ ∈ UC(P)`: no assignment McKelvey-covers the instance's assignment `μ`. -/
def InUC (I : Instance) : Prop :=
  ¬ ∃ l : Equiv.Perm (Agent I), Covers I (house I l) (mu I)

/-- Prefix-free framing of a bit string: each bit `b` becomes `true, b`, then a final `false`. -/
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free binary code of a natural number (length `O(log (n + 1))`). -/
def encNat (n : ℕ) : List Bool :=
  frame ((Nat.digits 2 n).map (fun d => d == 1))

/-- Prefix-free code of a list from a prefix-free code of its elements: `true` before each
element, `false` at the end. -/
def encList {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (fun x => true :: e x) ++ [false]

/-- The binary code of an instance: the rankings, then `mu`. -/
def encInst (I : Instance) : List Bool :=
  encList (encList encNat) I.1 ++ encList encNat I.2

/-- The binary code of a pair of bit strings (the first one framed). -/
def encPair (p : List Bool × List Bool) : List Bool :=
  frame p.1 ++ p.2

/-- The binary code of a Boolean answer. -/
def encBool (b : Bool) : List Bool := [b]

/-- Membership in the McKelvey uncovered set is decidable in deterministic polynomial time: a
polynomial-time multi-stack Turing machine answers correctly on every valid instance. -/
def InP : Prop :=
  ∃ f : Instance → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encInst encBool f) ∧
    ∀ I : Instance, Valid I → (f I = true ↔ InUC I)

/-- A language over `Bool` is in NP: it has a polynomial-time verifier with polynomially
bounded witnesses. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

/-- A language over `Bool` is in coNP: its complement is in NP. -/
def InCoNP (A : List Bool → Prop) : Prop :=
  InNP (fun w => ¬ A w)

/-- Membership in the McKelvey uncovered set is coNP-hard: every coNP language has a
polynomial-time many-one (Karp) reduction to it, mapping every word to a valid instance. -/
def CoNPHard : Prop :=
  ∀ A : List Bool → Prop, InCoNP A →
    ∃ f : List Bool → Instance,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encInst f) ∧
      ∀ w : List Bool, Valid (f w) ∧ (A w ↔ InUC (f w))

/-- Recognizing McKelvey uncovered assignments: deciding `μ ∈ UC(P)` is possible in polynomial
time, or it is coNP-hard. A proof of `¬ main` would show that neither holds. -/
theorem main : InP ∨ CoNPHard := by
  sorry

end OMA.S_mckelvey_uncovered_assignment_membership_complexity

import Mathlib

/-!
# Is every infinite binary sequence K-below a Martin-Löf random sequence?

Source: Y. Wang, Incompatibility and the existential theory of the K-degrees,
arXiv:2611.38265v1 (27 Nov 2026), https://arxiv.org/abs/2611.38265, Section 3 and
Section 15.1, open question (L6) (also (L13)).
Original question: J. S. Miller and A. Nies, Randomness and computability: open questions,
Bull. Symbolic Logic 12 (2006), 390-410, Question 9.8.
Site problem: every-real-k-below-random.
Credit: @happyc0der

## The question

Miller and Nies, Question 9.8: For every A ∈ 2^ω, is there a 1-random set X ≥_K A?
The source restates it in Section 3 (Question 9.8 of [21] asks: for every A ∈ 2^ω, is there
a random X with A ≤_K X? It is still open.) and as (L6): Is every real K-below a random real?
Open; see Sections 6-13 of this paper and [31]. The analogue for rK fails [6].
Item (L13) of the source records the same question as Question 6 of G. Barmpalias,
Algorithmic randomness and measures of complexity, Bull. Symbolic Logic 19 (2013): is every
real reducible to a random real under ≤_rK or under ≤_K? The rK part is answered
negatively [6]; the ≤_K part is (L6).

Conventions of the sources. Sets of natural numbers, reals and sequences are the infinite
binary sequences, the elements of 2^ω, and X↾n is the prefix of length n of X. K is
prefix-free Kolmogorov complexity with respect to a fixed universal prefix-free machine.
X ≤_K Y means K(X↾n) ≤ K(Y↾n) + O(1) for all n (Miller-Nies Section 9, source Section 2).
Random means Martin-Löf random (the same as 1-random), and by the Levin-Schnorr theorem
(Theorem 2.1 of Miller-Nies, attributed there to Schnorr; source Section 2) X is random iff
K(X↾n) ≥ n - O(1). The site states the problem in this form: is there for every x a random
y (K(y↾n) ≥ n - constant for all n) with K(x↾n) ≤ K(y↾n) + constant for all n?

Miller and Nies expect the answer yes: in the sentence before Question 9.8 they write that,
as ML-random sets have high K-complexity, one might expect an affirmative answer.

Status: open (the source, November 2026). Known cases of a positive answer for a given x:
x random (take y = x); K(x↾n) ≤ n + O(1) for all n (then x is K-below every random real,
source Proposition 7.1); lim sup K(x↾n)/n < 1 (then x has a common K-upper bound with every
real, source Proposition 7.2, which uses X. Zhao, arXiv:2611.01421: every real has a K-upper
bound B with K(B↾n) ≥ n - o(n); a common K-upper bound of x and a random real is random,
source equation (1), so x is K-below a random real).
The variant with rK-reducibility (K(x↾n | y↾n) bounded) has the answer no:
G. Barmpalias and L. Liu, arXiv:2610.39174, construct a real that is not rK-reducible to
any Martin-Löf random real. By source Proposition 3.2(b), a counterexample to the question
here is precisely a real that has no common K-upper bound with any random real.

## What `main` states

`main` asserts the answer yes, the one Miller and Nies expect: an optimal prefix-free machine
exists, and for every optimal prefix-free machine U and every sequence x there is a sequence
y that is random (∃ c, ∀ n, n ≤ K_U(y↾n) + c) and K-above x
(∃ c, ∀ n, K_U(x↾n) ≤ K_U(y↾n) + c). A disproof of `main` answers the question no (see the
item on the direction below).

## Modelling choices

* Sequences are `x : ℕ → Bool` and words are `List Bool`. `pre x n` is x↾n, the word
  x 0, ..., x (n - 1), empty for n = 0.
* Machines are partial functions `U : List Bool →. List Bool` from programs to outputs.
  `PrefixMachine U`: U is partial recursive (Mathlib's `Partrec`, through the standard
  `Primcodable` coding of `List Bool`) and its halting programs form a prefix-free set: no
  halting program is a proper prefix of another one. `Optimal U`: U is a prefix machine that
  simulates every prefix machine V with an overhead c that depends on V only: whenever V
  prints s on program p, U prints s on some program q with length q ≤ length p + c. These
  are the definitions of the merged statement mo-314767 (mo-474295 uses their relativized
  form). A universal prefix-free machine, U(1^e 0 p) = V_e(p) for an effective list (V_e)
  of all prefix machines, is optimal, and the fixed universal prefix-free machine of the
  sources is optimal in this sense.
* `K U s` is the length of a shortest U-program for s, an `sInf` in ℕ. For optimal U every
  word s has a U-program (U simulates the prefix machine that prints s on the empty program
  and halts on nothing else), so the infimum is attained and the junk value of an empty
  `sInf` never arises.
* Why every optimal machine: for optimal U and U' there is c with K_U(s) ≤ K_U'(s) + c for
  all s (invariance theorem: U simulates U'). Randomness in the Levin-Schnorr form and ≤_K
  are unchanged when K changes by a bounded amount, so the answer is the same for every
  optimal machine, and the fixed universal machine of the sources is one of them. Stating
  the claim for all optimal U is therefore equivalent to stating it for that fixed machine.
  The first conjunct ∃ U, Optimal U (true: a universal prefix-free machine exists) makes
  sure that `main` is not vacuous, as in mo-314767 and mo-474295.
* Randomness is the Levin-Schnorr form K(y↾n) ≥ n - c used by the site and by the source,
  equivalent to Martin-Löf randomness (Miller-Nies Theorem 2.1); Schnorr's strict form
  K(y↾n) > n - d differs only in the constant. Mathlib has no Martin-Löf tests, and this
  form keeps the whole statement about one machine.
* The constants range over ℕ. A negative constant gives a stronger condition, which implies
  the one with constant 0, so nothing is lost. The bounds are required for all n, including
  n = 0, where they hold trivially.
* Direction: by the invariance item, `main` is equivalent to the answer yes for the fixed
  machine of the sources. Since optimal machines exist, a disproof of `main` gives an optimal
  U and a sequence x such that no random y satisfies x ≤_K y, which by invariance is the
  answer no.
* Not included: the rK variant (answered no by Barmpalias and Liu) and the equivalent
  reformulation through compatibility in the K-degrees (source Proposition 3.2(b)).
-/

namespace OMA.S_every_real_k_below_random

/-- A prefix machine: a partial recursive function from binary programs to binary words
whose halting programs form a prefix-free set. -/
def PrefixMachine (U : List Bool →. List Bool) : Prop :=
  Partrec U ∧ ∀ p q : List Bool, (U p).Dom → (U q).Dom → p <+: q → p = q

/-- An optimal prefix machine: a prefix machine that simulates every prefix machine `V`
with an additive overhead `c` in program length that depends on `V` only. -/
def Optimal (U : List Bool →. List Bool) : Prop :=
  PrefixMachine U ∧ ∀ V : List Bool →. List Bool, PrefixMachine V → ∃ c : ℕ,
    ∀ p s : List Bool, s ∈ V p → ∃ q : List Bool, s ∈ U q ∧ q.length ≤ p.length + c

/-- Prefix-free complexity `K_U(s)`: the length of a shortest `U`-program printing `s`. -/
noncomputable def K (U : List Bool →. List Bool) (s : List Bool) : ℕ :=
  sInf {n : ℕ | ∃ p : List Bool, s ∈ U p ∧ p.length = n}

/-- The prefix x↾n of length `n` of the sequence `x`: the word x 0, ..., x (n - 1). -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i

/-- Martin-Löf randomness in the Levin-Schnorr form: K_U(y↾n) ≥ n - c for a constant `c`
and all `n`. -/
def Random (U : List Bool →. List Bool) (y : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, n ≤ K U (pre y n) + c

/-- K-reducibility x ≤_K y: K_U(x↾n) ≤ K_U(y↾n) + c for a constant `c` and all `n`. -/
def KLE (U : List Bool →. List Bool) (x y : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, K U (pre x n) ≤ K U (pre y n) + c

/-- Miller-Nies Question 9.8 ((L6) of arXiv:2611.38265), answer yes: an optimal prefix
machine exists, and for every optimal prefix machine `U`, every sequence `x` is K-below some
Martin-Löf random sequence `y`. -/
theorem main :
    (∃ U : List Bool →. List Bool, Optimal U) ∧
      ∀ U : List Bool →. List Bool, Optimal U →
        ∀ x : ℕ → Bool, ∃ y : ℕ → Bool, Random U y ∧ KLE U x y := by
  sorry

end OMA.S_every_real_k_below_random

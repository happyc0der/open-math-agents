import Mathlib

/-!
# Two sequences that are not K-trivial but never complex at the same time

Source: Y. Wang, Incompatibility and the existential theory of the K-degrees,
arXiv:2611.38265v1 (27 Nov 2026), https://arxiv.org/abs/2611.38265, Section 15.1,
open question (L12).
Site problem: simple-minimal-pair-k.
Credit: @happyc0der

## The question

(L12) of the source, which cites Barmpalias's survey [5, Q. 5]: Are there non-K-trivial X, Y
and c with min{K(X↾n), K(Y↾n)} ≤ K(n) + c for all n? (Such a pair is a minimal pair of a
particularly simple kind.) Negative for c.e. reals [2, Corollary 1.7]; open in general.

The survey is G. Barmpalias, Algorithmic randomness and measures of complexity,
Bull. Symbolic Logic 19 (2013), 318-350. Its Question 5 reads, in the Isaac Newton Institute
preprint NI12073 of the survey: Is there a pair of sets X, Y which are not K-trivial and a
constant c such that ∀n min{K(X↾n), K(Y↾n)} ≤ K(n) + c?
The same question is (1.4) in [2] = G. Barmpalias, Universal computably enumerable sets and
initial segment prefix-free complexity, Inform. and Comput. 233 (2013), 41-59
(arXiv:1110.1864): Is there a pair of sequences X, Y which are not K-trivial but
min{K(X↾n), K(Y↾n)} - K(n) has a constant upper bound?

Conventions of the sources: K is prefix-free Kolmogorov complexity with respect to a fixed
optimal (universal) prefix-free machine; X↾n is the prefix of length n of X ∈ 2^ω; X is
K-trivial if ∃c ∀n K(X↾n) ≤ K(n) + c, where [2] says that K(n) may be identified with K(0^n).

Status: open. By [2, Corollary 1.7], if finitely many c.e. (left-c.e.) reals are all not
K-trivial, then for every c some n has K(A_i↾n) > K(n) + c for all of them; so no such pair
consists of two c.e. reals, and [2] states that the general case is unknown. The source lists
the question as open (status as of November 2026).

## What `main` states

`main` asserts the answer yes: there are sequences x, y, neither K-trivial, and a constant c
with min(K(x↾n), K(y↾n)) ≤ K(n) + c for every n. A disproof of `main` answers the question
no. The sources conjecture neither answer.

## Modelling choices

* Sets of natural numbers, or reals in 2^ω, are infinite binary sequences `x : ℕ → Bool`.
  `pre x n` is x↾n, the word x 0, ..., x (n - 1) (empty for n = 0). Binary words are
  `List Bool`.
* Machines are Mathlib's codes `Nat.Partrec.Code`, which list all partial recursive functions
  on ℕ. A code c runs program p (a word) as `c.eval (encode p)`, and it prints the word s on p
  when `encode s` is the result; here `encode` is the injective `Encodable` coding of
  `List Bool`. Inputs or results that are not codes of words play no role. `PrefixFree c`
  says that no program on which c halts is a proper prefix of another program on which c
  halts.
* `K s` is the least value of `encode c + length p` over prefix-free codes c and programs p
  on which c prints s. The set is never empty (a code that halts only on the empty program
  and prints s there is prefix-free), so `sInf` is its minimum.
* `K` is prefix-free complexity up to an additive constant. Let U be an optimal prefix-free
  machine and K_U its complexity. (i) U is partial recursive, so some code c_U computes it
  on codes of words (`Nat.Partrec.Code.exists_code`), and c_U is prefix-free because the
  domain of U is; hence K(s) ≤ encode c_U + K_U(s). (ii) Let M be the machine that reads a
  block 1^e 0 and then runs, on the rest of its input, the prefix-free version of the code
  with index e: the halting programs of that code are enumerated by dovetailing, and a
  program is accepted only if it is not comparable (prefix or extension) with a program
  accepted earlier. M is partial recursive with prefix-free domain, and the prefix-free
  version of a code that is already prefix-free is the code itself. So M prints s on
  1^(encode c) 0 p whenever c is prefix-free and prints s on p, and optimality of U gives
  K_U(s) ≤ encode c + 1 + length p + d_M. Hence |K - K_U| is bounded. K-triviality, and the
  existence of the constant c in the question, do not change when K changes by a bounded
  amount, so the question has the same answer for `K` as for K_U.
* K(n) is `Kn n`, the complexity of the word 0^n, as allowed by [2]; any standard coding of
  n as a word gives the same values up to an additive constant.
* `KTrivial x` is ∃ d, ∀ n, K(x↾n) ≤ K(n) + d. The constants d and c range over ℕ, which
  loses nothing (a negative constant can be replaced by 0). The bound is required for every
  n, including n = 0.
* X ≠ Y is not required, as in the sources: for X = Y the bound would make X K-trivial.
-/

namespace OMA.S_simple_minimal_pair_k

/-- A code is prefix-free on binary programs: if it halts on the codes of two words, one a
prefix of the other, then the two words are equal. -/
def PrefixFree (c : Nat.Partrec.Code) : Prop :=
  ∀ p q : List Bool, p <+: q → (c.eval (Encodable.encode p)).Dom →
    (c.eval (Encodable.encode q)).Dom → p = q

/-- Prefix-free complexity of a word `s`, up to an additive constant: the least value of
`encode c + length p` over prefix-free codes `c` and programs `p` on which `c` prints `s`. -/
noncomputable def K (s : List Bool) : ℕ :=
  sInf {m : ℕ | ∃ (c : Nat.Partrec.Code) (p : List Bool), PrefixFree c ∧
    Encodable.encode s ∈ c.eval (Encodable.encode p) ∧ m = Encodable.encode c + p.length}

/-- K(n), taken as the complexity of the word 0^n. -/
noncomputable def Kn (n : ℕ) : ℕ := K (List.replicate n false)

/-- The prefix x↾n of length `n` of the sequence `x`. -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => x i

/-- `x` is K-trivial: K(x↾n) ≤ K(n) + d for a constant `d` and all `n`. -/
def KTrivial (x : ℕ → Bool) : Prop := ∃ d : ℕ, ∀ n : ℕ, K (pre x n) ≤ Kn n + d

/-- Barmpalias's Question 5 ((L12) of arXiv:2611.38265), positive answer: there are
sequences `x`, `y`, neither K-trivial, and a constant `c` with
min(K(x↾n), K(y↾n)) ≤ K(n) + c for every `n`. -/
theorem main : ∃ x y : ℕ → Bool, ¬ KTrivial x ∧ ¬ KTrivial y ∧
    ∃ c : ℕ, ∀ n : ℕ, min (K (pre x n)) (K (pre y n)) ≤ Kn n + c := by
  sorry

end OMA.S_simple_minimal_pair_k

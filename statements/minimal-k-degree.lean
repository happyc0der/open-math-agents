import Mathlib

/-!
# Is there a minimal K-degree?

Source: Y. Wang, Incompatibility and the existential theory of the K-degrees,
arXiv:2611.38265v1 (27 Nov 2026), https://arxiv.org/abs/2611.38265, Section 15.1,
open question (L15); see also Section 13 (Route A, Proposition 13.3 and Remark 13.9(2)).
Original question: G. Barmpalias, Algorithmic randomness and measures of complexity,
Bull. Symbolic Logic 19 (2013), 318-350, Question 8.
Site problem: minimal-k-degree.
Credit: @happyc0der

## The question

(L15) of the source: [5, Q. 8] Is there a maximal K-degree (no, [17])? Is there a minimal
K-degree (open; Proposition 13.3 restricts where one could be)?
Here [5] is the survey of Barmpalias and [17] is L. Liu, There is no maximal K-degree,
arXiv:2609.11054. In the 2012 preprint version of the survey (begun during the author's visit to
the Isaac Newton Institute), Question 8 reads: Is there a maximal K-degree? Is there a minimal
K-degree? It is preceded by the sentence: Despite the results on the K-degrees of 1-random reals
in [MY10] the existence of maximal or minimal K-degrees is open. Here [MY10] is J. S. Miller and
L. Yu, Oscillation in the initial segment complexity of random reals, Adv. Math. (2010).
The maximal half has been answered (no maximal K-degree, Liu); this file states the minimal
half, which is the site problem. The site puts it as follows: K(s) is the length of a shortest
self-delimiting program for the word s, x|n is the word of the first n bits of the sequence x,
and x ≤ y means K(x|n) ≤ K(y|n) + constant for all n; is there a sequence x that is not at the
bottom (not x ≤ 000...) such that every y ≤ x satisfies y ≤ 000... or x ≤ y?

Conventions of the sources. Reals are infinite binary sequences, the elements of 2^ω, and X↾n
is the prefix of length n of X. K is prefix-free Kolmogorov complexity with respect to a fixed
universal (optimal) prefix-free machine. X ≤_K Y means K(X↾n) ≤ K(Y↾n) + O(1) for all n, that
is ∃ c ∀ n, K(X↾n) ≤ K(Y↾n) + c (source Section 2; survey (2.1), after Downey, Hirschfeldt and
LaForte). The K-degrees are the classes of the preorder ≤_K, ordered by ≤_K. Their least element
consists of the K-trivial reals, those with ∃ c ∀ n, K(X↾n) ≤ K(n) + c, which the survey
describes as the reals as simple as the infinite sequence of 0s (source Section 1, survey
Section 2.4). A minimal K-degree is a degree above the least one with no degree strictly between
the two. Remark 13.9(2) of the source writes the existence of a minimal degree as the ∃∀
sentence ∃x ∃w ∀y ∀z [x ≰ w ∧ (y ≤ x → (x ≤ y ∨ y ≤ z))] and says that its truth value is not
known.

Status: open. The source (November 2026) lists it as open, and its Section 13 adds that
Barmpalias and Liu (arXiv:2610.39172) record it as unsolved. Proposition 13.3 of the source: if
the K-degree of y is minimal, then K(y↾n) ≤ K(n) + h(n) + O(1) for every computable,
nondecreasing, unbounded h, so a real of minimal K-degree, if there is one, lies in the narrow
zone between trivial and nontrivial initial segment complexity. Related facts quoted by the
sources: there is a minimal C-degree (plain complexity; Merkle and Stephan, CCC 2007, Theorem 17),
there is a minimal rK-degree (Raichev and Stephan), there is no maximal K-degree (Liu), and the
K-degrees of 1-random reals have no maximal or minimal elements (Miller and Yu, Adv. Math. 2010,
as reported by the survey). By Section 15.3 of the source, a negative answer would show that the
K-degrees and the C-degrees are not elementarily equivalent.

## What `main` states

`main` asserts the answer yes: an optimal prefix-free machine exists, and for every optimal
prefix-free machine U there is a sequence x of minimal K-degree, that is, x is not K-below 000...
(x is not K-trivial), and every y that is K-below x is K-below 000... (y is K-trivial) or K-above
x (so y has the degree of x). A disproof of `main` answers the question no: there is no minimal
K-degree (see the item on the direction below). The sources conjecture neither answer.

## Modelling choices

* Sequences are `x : ℕ → Bool`, with `false` as the bit 0, and words are `List Bool`.
  `pre x n` is x↾n, the word x 0, ..., x (n - 1), empty for n = 0. `zeros` is 000....
* Machines, optimality and K are those of the merged statement mo-314767. Machines are partial
  functions `U : List Bool →. List Bool` from programs to outputs. `PrefixMachine U`: U is partial
  recursive (Mathlib's `Partrec`, through the standard `Primcodable` coding of `List Bool`) and no
  halting program is a proper prefix of another halting program. `Optimal U`: U is a prefix
  machine that simulates every prefix machine V with an additive overhead c that depends on V
  only: whenever V prints s on program p, U prints s on some program q with
  length q ≤ length p + c. A universal
  prefix-free machine, U(1^e 0 p) = V_e(p) for an effective list (V_e) of all prefix-free
  machines, is optimal in this sense, so optimal machines exist, and the fixed universal machine
  of the sources is one of them.
* `K U s` is the length of a shortest U-program for s, an `sInf` in ℕ. For optimal U every word s
  has a U-program (U simulates the prefix machine that prints s on the empty program and halts on
  nothing else), so the infimum is attained and the junk value of an empty `sInf` never arises.
* `KLE U x y` is x ≤_K y. The constant ranges over ℕ, which loses nothing (a negative constant
  gives a stronger condition, which implies the one with constant 0), and the bound is required
  for every n, including n = 0.
* The bottom. `KLE U y zeros` is y ≤_K 000..., the site's wording for y being at the bottom. It
  is K-triviality: 0^n and n are computable from each other, so K(0^n) = K(n) + O(1) for any
  standard coding of n as a word. Moreover 000... is K-below every sequence z when U is optimal
  (the prefix machine that runs U and replaces every output bit by 0 turns a U-program for z↾n
  into a program for 0^n), so the K-trivial sequences form the least K-degree, as in the sources.
* Minimality is stated for sequences rather than for degree classes. `MinimalKDegree U x` says
  that x is not K-trivial and that every y ≤_K x is K-trivial or satisfies x ≤_K y, that is, y
  has the degree of x. This says exactly that the degree of x is not the least degree and that no
  degree lies strictly between the least degree and the degree of x; it depends only on the
  degree of x. With w = 000... it is the sentence of Remark 13.9(2) quoted above (if x ≰ w for
  some w then x is not K-trivial, and y ≤ z for every z holds exactly when y is K-trivial).
* Why every optimal machine: for optimal U and U' there is c with K_U(s) ≤ K_U'(s) + c for all s
  (invariance theorem: U simulates U'), so `KLE U` and `KLE U'` are the same relation and
  `MinimalKDegree U x` does not depend on the optimal machine U. The claim for all optimal U is
  therefore equivalent to the claim for the fixed universal machine of the sources. The first
  conjunct ∃ U, Optimal U (true) makes sure that `main` is not vacuous, as in mo-314767.
* Direction: since optimal machines exist, a disproof of `main` gives an optimal U for which no
  sequence has minimal K-degree, which by invariance is the answer no for the machine of the
  sources.
* Not included: the maximal half of Question 8 (answered no by Liu), Question 13.1 of the source
  (a minimal degree among the sparse codes S_V), and the restriction of Proposition 13.3.
-/

namespace OMA.S_minimal_k_degree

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

/-- K-reducibility x ≤_K y: K_U(x↾n) ≤ K_U(y↾n) + c for a constant `c` and all `n`. -/
def KLE (U : List Bool →. List Bool) (x y : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, K U (pre x n) ≤ K U (pre y n) + c

/-- The sequence 000.... -/
def zeros : ℕ → Bool := fun _ => false

/-- `x` has minimal K-degree: `x` is not K-below 000... (not K-trivial), and every `y` that is
K-below `x` is K-below 000... or K-above `x`. -/
def MinimalKDegree (U : List Bool →. List Bool) (x : ℕ → Bool) : Prop :=
  ¬ KLE U x zeros ∧ ∀ y : ℕ → Bool, KLE U y x → KLE U y zeros ∨ KLE U x y

/-- Barmpalias's Question 8, minimal half ((L15) of arXiv:2611.38265), answer yes: an optimal
prefix machine exists, and for every optimal prefix machine `U` some sequence has minimal
K-degree. -/
theorem main :
    (∃ U : List Bool →. List Bool, Optimal U) ∧
      ∀ U : List Bool →. List Bool, Optimal U → ∃ x : ℕ → Bool, MinimalKDegree U x := by
  sorry

end OMA.S_minimal_k_degree

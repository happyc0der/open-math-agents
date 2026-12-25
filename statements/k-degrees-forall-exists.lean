import Mathlib

/-!
# Two quantifiers on the K-degrees

Source: Y. Wang, Incompatibility and the existential theory of the K-degrees,
arXiv:2611.38265v1 (27 Nov 2026), https://arxiv.org/abs/2611.38265, Section 15.2, open question
(S2); see also Section 2 (conventions), Section 9 (Corollary 9.3) and Remark 13.9.
Site problem: k-degrees-forall-exists.
Credit: @happyc0der

## The question

(S2) of the source: Are the ∀∃ and ∃∀ theories of (D_K, ≤) decidable? (The latter contains the
sentence: there is a minimal degree. For the Turing degrees the ∀∃ theory is decidable and the
∃∀∃ theory is not.)

The site asks for the ∀∃ half: K(s) is the length of the shortest self-delimiting program for
the word s, and x|n is the word of the first n bits of the infinite sequence x; order the
infinite sequences by x ≤ y if K(x|n) ≤ K(y|n) + constant for all n; is there an algorithm that
decides which sentences, for all x1..xm there are y1..yk with (a combination of ≤ without
quantifiers), are true in this order?

Conventions of the source (Sections 2 and 9). Reals are infinite binary sequences, the elements
of 2^ω, and X↾n is the prefix of length n of X. K is prefix-free Kolmogorov complexity with
respect to a fixed universal prefix-free machine. X ≤_K Y means K(X↾n) ≤ K(Y↾n) + O(1) for all
n, and D_K = (2^ω / ≡_K, ≤) is the partial order of the K-degrees. The ∀∃ theory of (D_K, ≤) is
the set of true sentences ∀x_1 ... ∀x_m ∃y_1 ... ∃y_k θ with θ quantifier-free in the language
of partial orders (atoms u ≤ v and u = v).

Status: open. The source lists (S2) among its questions about the structure as a whole and
knows no decidability or undecidability result for the theory of D_K (Section 13; it expects
the full theory to be undecidable). What is known (Remark 13.9): the existential theory of
(D_K, ≤, ⊥), ⊥ being incompatibility, is decidable, because every finite configuration of ≤
and ⊥ allowed by two obvious axioms occurs (Corollary 9.3); in particular the existential
theory of (D_K, ≤) is decidable. The next level contains open problems: the sentence (there is
a minimal degree) is the ∃∀ sentence ∃x ∃w ∀y ∀z [x ≰ w ∧ (y ≤ x → (x ≤ y ∨ y ≤ z))], whose
truth value is not known, so a decision procedure for the two-quantifier fragment, applied to
this sentence, would settle the minimal degree problem (Remark 13.9(2)). Some ∀∃ sentences whose truth value
is known: there is no maximal K-degree (L. Liu, arXiv:2609.11054), so ∀x ∃y (x ≤ y ∧ ¬ y ≤ x)
is true; D_K is not an upper semilattice (J. S. Miller and L. Yu, Trans. Amer. Math. Soc. 360
(2008)), so ∀x ∀y ∃z (x ≤ z ∧ y ≤ z) is false (source, Proposition 15.1(a)).

## What `main` states

`main` asserts the answer yes: an optimal prefix machine exists, and for every optimal prefix
machine U the set of codes of true ∀∃ sentences is decidable (`ComputablePred`). A disproof of
`main` answers the question no (see the item on the direction below). The source conjectures
neither answer; the yes direction follows the analogy with the Turing degrees, whose ∀∃ theory
is decidable.

## Modelling choices

* Sequences are `x : ℕ → Bool` (`false` is the bit 0), words are `List Bool`, and `pre x n` is
  x↾n, the word x 0, ..., x (n - 1).
* Machines, optimality and K are those of the merged statement mo-314767. `PrefixMachine U`:
  U is partial recursive (Mathlib's `Partrec`, through the standard `Primcodable` coding of
  `List Bool`) and no halting program is a proper prefix of another halting program.
  `Optimal U`: U is a prefix machine that simulates every prefix machine V with an additive
  overhead c that depends on V only. A universal prefix-free machine is optimal in this sense,
  so optimal machines exist, and the fixed universal machine of the source is one of them.
  `K U s` is the length of a shortest U-program for s (an `sInf` in ℕ; for optimal U every
  word has a program, so the infimum is attained).
* `KLE U x y` is x ≤_K y: ∃ c ∀ n, K U (x↾n) ≤ K U (y↾n) + c, with c in ℕ (a negative constant
  would only strengthen the condition) and the bound required for every n, including n = 0.
* Degrees versus sequences. The quantifiers range over sequences rather than over K-degrees.
  This changes nothing: every degree is the degree of a sequence, and the truth value of an atom
  z_i ≤_K z_j depends only on the degrees of z_i and z_j, since `KLE U` is a preorder. So a
  sentence is true in the preordered set of sequences exactly when it is true in the quotient
  partial order D_K.
* Equality. In the partial order D_K, a = b holds iff a ≤ b and b ≤ a, so every
  quantifier-free formula of the language with ≤ and = is equivalent to a Boolean combination
  of the atoms z_i ≤ z_j alone (in sequence terms, a = b becomes mutual K-reducibility).
* Codes of sentences. A sentence is coded by c = (m, k, φ) : ℕ × ℕ × List (List Bool), with
  c.1 = m, c.2.1 = k and c.2.2 = φ. Its variables are z_0, ..., z_(m+k-1), listed by
  `Fin.append x y`: the first m are the universally quantified x_1, ..., x_m and the last k the
  existentially quantified y_1, ..., y_k. The quantifier-free matrix is given by its truth
  table. The atom table of a tuple z of n sequences is the list of n^2 Booleans whose entry
  number i * n + j (counted from 0) is the truth value of z_i ≤_K z_j (`IsAtomTable`), and φ
  lists the atom tables on which the matrix is true. `Holds U m k φ` says: for all x_1, ..., x_m
  there are y_1, ..., y_k such that the atom table of (x_1, ..., x_m, y_1, ..., y_k) is a member
  of φ.
* Why the coding is faithful. The truth value of a quantifier-free matrix θ at a tuple depends
  only on the atom table of the tuple. So ∀x ∃y θ is true exactly when `Holds U m k φ_θ` for
  φ_θ the list of all Boolean lists of length (m+k)^2 on which θ, read as a function of the
  atom table, is true; φ_θ is computable from θ. Conversely the code (m, k, φ) is the sentence
  whose matrix is the disjunction, over the members of φ of length (m+k)^2, of the conjunction
  of the literals they prescribe (z_i ≤ z_j, or its negation). Both translations are
  computable, so the set of true codes is decidable exactly when the ∀∃ theory of (D_K, ≤) is.
  A member of φ of the wrong length never matches, nor does a list that is the atom table of
  no tuple (for instance one with a false diagonal entry); such members are allowed and simply
  never contribute.
* Degenerate cases. m = 0 (existential sentences) and k = 0 (universal sentences, negations of
  existential ones) are allowed, as special ∀∃ sentences; both kinds are decidable by
  Corollary 9.3(c), so allowing them changes nothing. For m + k = 0 the only atom table is the
  empty list, so the code (0, 0, [[]]) is the true sentence and (0, 0, []) the false one.
* Scratch checks of the coding (all for the definitions below): the index arithmetic and the
  order of the variables on small rows; that every Boolean function of the atom table has a
  code with the right truth value (the faithfulness item above); that the atom table depends
  only on the K-degrees; that the truth value of a code is the same for all optimal machines;
  that, for optimal U, the code of ∀x ∃y ¬ x ≤ y is false, that of ∀x ∀x' ∃y (y ≤ x ∧ y ≤ x')
  is true, and that the code of the negated minimal degree sentence (see the item on the ∃∀
  half below) holds iff no sequence has minimal K-degree.
* Decidable means Mathlib's `ComputablePred` on ℕ × ℕ × List (List Bool) with its standard
  `Primcodable` encoding: some `DecidablePred` instance makes the Bool-valued indicator a total
  computable function of the code. One algorithm must work for all m and k. A mere `Decidable`
  instance exists classically for every predicate and is not what is asked.
* Why every optimal machine: for optimal U and U' there is c with K_U(s) ≤ K_U'(s) + c for all
  s (invariance theorem: U simulates U'), so `KLE U` and `KLE U'` are the same relation and
  `Holds U` and `Holds U'` are the same predicate. The claim for all optimal U is therefore the
  claim for the fixed universal machine of the source. The first conjunct ∃ U, Optimal U (true)
  makes sure that `main` is not vacuous, as in mo-314767.
* Direction: since optimal machines exist, a disproof of `main` gives an optimal U for which
  the set of true codes is not computable, which by invariance is the answer no for the
  machine of the source.
* The ∃∀ half of (S2) is the same question: σ ∃∀ is true iff the ∀∃ sentence obtained by
  negating it (negate the matrix) is false, so the ∀∃ theory is decidable iff the ∃∀ theory
  is. For instance the negation of the minimal degree sentence above is the ∀∃ sentence
  ∀x ∀w ∃y ∃z [x ≤ w ∨ (y ≤ x ∧ ¬ x ≤ y ∧ ¬ y ≤ z)], with m = 2 and k = 2.
* Not included: incompatibility ⊥ as a primitive, the full first-order theory (S1), and the
  other questions of the source.
-/

namespace OMA.S_k_degrees_forall_exists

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

/-- `row` is the atom table of the tuple `z` of `n` sequences: it has `n ^ 2` entries, and its
entry number `i * n + j` (counted from 0) is `true` exactly when z_i ≤_K z_j. -/
def IsAtomTable (U : List Bool →. List Bool) (n : ℕ) (z : Fin n → ℕ → Bool)
    (row : List Bool) : Prop :=
  row.length = n ^ 2 ∧
    ∀ i j : Fin n, (row.getD ((i : ℕ) * n + (j : ℕ)) false = true ↔ KLE U (z i) (z j))

/-- The ∀∃ sentence coded by `(m, k, φ)` is true in the K-degrees: for all sequences
x_1, ..., x_m there are sequences y_1, ..., y_k such that the atom table of the tuple
(x_1, ..., x_m, y_1, ..., y_k) is a member of `φ`, the list of atom tables on which the
quantifier-free matrix of the sentence is true. -/
def Holds (U : List Bool →. List Bool) (m k : ℕ) (φ : List (List Bool)) : Prop :=
  ∀ x : Fin m → ℕ → Bool, ∃ y : Fin k → ℕ → Bool,
    ∃ row ∈ φ, IsAtomTable U (m + k) (Fin.append x y) row

/-- Question (S2) of arXiv:2611.38265, ∀∃ half, answer yes: an optimal prefix machine exists,
and for every optimal prefix machine `U` the set of codes `(m, k, φ)` of the true ∀∃ sentences
of the K-degrees is decidable. A disproof shows that the ∀∃ theory of the K-degrees is
undecidable. -/
theorem main :
    (∃ U : List Bool →. List Bool, Optimal U) ∧
      ∀ U : List Bool →. List Bool, Optimal U →
        ComputablePred fun c : ℕ × ℕ × List (List Bool) => Holds U c.1 c.2.1 c.2.2 := by
  sorry

end OMA.S_k_degrees_forall_exists

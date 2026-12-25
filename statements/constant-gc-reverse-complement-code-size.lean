import Mathlib

/-!
# Maximum size of a length-10 constant-GC reverse-complement DNA code at distance 7

Source: https://www.orlabanalytics.ca/lnms/archive/v6/lnmsv6p167.pdf#page=8
Credit: @happyc0der

## The source claim

Montemanni, Smith and Koul, Three metaheuristics for the construction of constant GC-content DNA
codes, Lecture Notes in Management Science 6 (2014) 167-175. On p. 168 a DNA word of length `n` is
a string of length `n` over the alphabet `{A, C, G, T}`, a code is a set of such words, and three
constraints are defined:

* Hamming Distance constraint (HD): for all pairs of DISTINCT words `s1` and `s2` in the code,
  `H(s1, s2) >= d`, where `H` is the number of positions at which the two words differ;
* GC-content constraint (GC): a fixed number `w` (taken there to be `n / 2` rounded down) of
  letters of each word are either `G` or `C`;
* Reverse complement Hamming distance constraint (RC): for a word `s = x1 x2 ... xn` the
  Watson-Crick complement is `wcc(s) = xn^C x(n-1)^C ... x1^C`, where `A^C = T`, `C^C = G`,
  `G^C = C`, `T^C = A`; for ALL (not necessarily distinct) pairs of words `s1` and `s2` in the
  code, `H(s1, wcc(s2)) >= d`.

`A_4^{GC,RC}(n,d,w)` is then defined on p. 168 as the maximum number of codewords in a DNA code
satisfying all three constraints. The problem posed is to determine `A_4^{GC,RC}(10,7,5)`, i.e.
the case `n = 10`, `d = 7`, `w = 5 = 10 / 2`.

## Modelling choices

* The alphabet is the four-element inductive type `Base` with constructors `A`, `C`, `G`, `T`, so
  no numerical encoding of the bases has to be trusted; `Word` is `Fin 10 -> Base`, a length-10
  word with positions indexed from `0` to `9`.
* `comp` is the letter-wise Watson-Crick complement `A <-> T`, `C <-> G` of the source, and
  `wcc y i = comp (y i.rev)` is the source's `wcc(x1 ... xn) = xn^C ... x1^C`: `Fin.rev i`
  sends the 0-indexed position `i` to `9 - i`, so position `i` of `wcc y` carries the complement
  of the letter of `y` at position `9 - i`. A scratch check confirms `wcc` is an involution.
* Distances use Mathlib's `hammingDist` from `Mathlib.InformationTheory.Hamming`, which is by
  definition the cardinality of the set of positions where the two words differ, exactly the
  source's `H`. No distance is hand-rolled.
* `gcCount x` counts the positions carrying `G` or `C`; the GC constraint is `gcCount x = 5`,
  an exact count, as in a fixed number `w` of letters of each word being either `G` or `C`.
* `IsCode S` is the conjunction of the three constraints for `d = 7`. The asymmetry between the
  second and third clauses is deliberate and follows the source p. 168 exactly: the HD constraint
  is quantified over distinct pairs only, while the RC constraint is quantified over all ordered
  pairs INCLUDING `x = y`, so every codeword must itself be at distance at least `7` from its own
  reverse complement.
* A code is a `Finset Word`, so its cardinality is `S.card` and the set of attainable cardinalities
  is `{m | exists S, IsCode S and S.card = m}`. The empty code is admissible, so this set contains
  `0` and is nonempty; it is also bounded, since `Word` is finite. `IsGreatest` of that set asserts
  both that a code of the stated size exists and that no code is larger, which is exactly what the
  source means by the maximum number of codewords, and what an exact answer must deliver.

## What `main` asserts, and the status of the value 17

Table 2 on p. 174 of the source tabulates LOWER BOUNDS for `A_4^{GC,RC}(n,d,w)`; its entry at
`n = 10`, `d = 7` is `17`, in bold with superscript `N`, meaning a new best lower bound found by
the paper's variable neighbourhood search (the previous best from the literature, in the `B` row,
is `16`). The paper fixes two optimality markers on p. 172: entries followed by periods are
optimal by the Johnson-type upper bounds in King (2003), and entries followed by colons are
optimal by max-clique computations in Chee and Ling (2008). The `(10,7,5)` entry carries NEITHER
marker, so the source does not claim that `17` is optimal, and no matching upper bound is
published.

Accordingly `17` is the conjectured value stated here, following the best known construction:
`main` asserts `A_4^{GC,RC}(10,7,5) = 17`, that is, that some admissible code has exactly `17`
words and that every admissible code has at most `17` words. A solution may prove this, or may
instead refute `main` by exhibiting an admissible code of `18` or more words, which would
determine a different value.

Checks run in scratch files, not part of the statement: `comp` and `wcc` are involutions;
`hammingDist` unfolds to the count of differing positions; and an explicit 17-word code satisfies
all three clauses of `IsCode`, its 17 GC counts, its 136 pairwise distances and its 153
reverse-complement distances having each been checked in Lean after the same code was verified
independently outside Lean. So the set of attainable cardinalities does contain `17`, and the
lower-bound half of `main` holds.
-/

namespace OMA.S_constant_gc_reverse_complement_code_size

/-- The four DNA bases: adenine, cytosine, guanine and thymine. -/
inductive Base : Type
  | A : Base
  | C : Base
  | G : Base
  | T : Base
  deriving DecidableEq

/-- A DNA word of length 10 over the alphabet `{A, C, G, T}`, positions indexed by `Fin 10`. -/
abbrev Word : Type := Fin 10 → Base

/-- The Watson-Crick complement of a single base: `A^C = T`, `C^C = G`, `G^C = C`, `T^C = A`. -/
def comp : Base → Base
  | .A => .T
  | .C => .G
  | .G => .C
  | .T => .A

/-- The reverse Watson-Crick complement of a word: `wcc(x1 x2 ... xn) = xn^C x(n-1)^C ... x1^C`.
Position `i` of `wcc y` is the complement of the letter of `y` at position `Fin.rev i`. -/
def wcc (y : Word) : Word := fun i => comp (y i.rev)

/-- The GC-content of a word: the number of positions whose letter is `G` or `C`. -/
def gcCount (x : Word) : ℕ := (Finset.univ.filter fun i => x i = Base.G ∨ x i = Base.C).card

/-- `S` is an admissible code for the parameters `(n, d, w) = (10, 7, 5)`: every word has
GC-content exactly `5`; distinct words are at Hamming distance at least `7`; and for all pairs
of words `x` and `y` of `S`, not necessarily distinct, `x` is at Hamming distance at least `7`
from the reverse Watson-Crick complement of `y`. -/
def IsCode (S : Finset Word) : Prop :=
  (∀ x ∈ S, gcCount x = 5) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 7 ≤ hammingDist x y) ∧
  (∀ x ∈ S, ∀ y ∈ S, 7 ≤ hammingDist x (wcc y))

/-- `A_4^{GC,RC}(10,7,5) = 17`: there is an admissible code with exactly `17` words, and every
admissible code has at most `17` words. The value `17` is the best known lower bound, from Table 2
on p. 174 of the source, where it carries no optimality marker; see the module docstring. -/
theorem main : IsGreatest {m : ℕ | ∃ S : Finset Word, IsCode S ∧ S.card = m} 17 := by
  sorry

end OMA.S_constant_gc_reverse_complement_code_size

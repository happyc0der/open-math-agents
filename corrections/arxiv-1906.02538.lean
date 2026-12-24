import Mathlib

/-!
# Finitely many primes p admit a (p, l)-universal diagonal ternary form

Source: https://arxiv.org/abs/1906.02538
Credit: Sudharsan Rajendiran

T. Hejda and V. Kala, Ternary quadratic forms representing a given arithmetic progression
(arXiv 1906.02538). A positive quadratic form is `(k, l)`-universal if it represents all the
numbers `k x + l` with `x` a non-negative integer.

Conjecture 2: there are only finitely many primes `p` and `1 ≤ l < p` possessing a diagonal
ternary positive `(p, l)`-universal quadratic form.

Conjecture 3 (stronger): the complete list of diagonal ternary positive `(p, l)`-universal forms
`⟨a, b, c⟩ = a x^2 + b y^2 + c z^2` for a prime `p` and `1 ≤ l < p` is
* `p = 2`: `l = 1`: `⟨1,1,2⟩, ⟨1,2,3⟩, ⟨1,2,4⟩`;
* `p = 3`: `l = 1`: `⟨1,1,3⟩, ⟨1,1,6⟩, ⟨1,3,3⟩, ⟨1,3,9⟩, ⟨1,6,9⟩`; `l = 2`: `⟨1,1,3⟩, ⟨1,1,6⟩, ⟨2,3,3⟩`;
* `p = 5`: `l = 1`: `⟨1,2,5⟩, ⟨1,5,10⟩`; `l = 2`: `⟨1,2,5⟩`; `l = 3`: `⟨1,2,5⟩`;
  `l = 4`: `⟨1,2,5⟩, ⟨1,5,10⟩`;
* `p = 7`: `l = 1`: `⟨1,2,7⟩, ⟨1,7,14⟩`; `l = 2`: `⟨1,2,7⟩`; `l = 3`: `⟨1,2,7⟩`;
* `p = 101`: `l = 98`: `⟨1,2,101⟩`.
main states Conjecture 2 only, the question asked here; Conjecture 3 is recorded above and in
`table` for reference.

Conventions: a diagonal ternary positive form is given by its coefficients `a, b, c ≥ 1`; it
represents `m` if `a u^2 + b v^2 + c w^2 = m` for some integers `u, v, w`. In the list, forms are
written with `a ≤ b ≤ c` (each diagonal form is listed once, up to permuting the variables).
Conjecture 2 is stated as finiteness of the set of pairs `(p, l)`, equivalent to finiteness of the
set of primes since `l < p`.

Correction: the merged main was the conjunction of Conjecture 2 and Conjecture 3. As
`IsUniversal` is unchanged by permuting `a, b, c`, the list part implies the finiteness part, so
main was equivalent to Conjecture 3, which is strictly stronger than the question asked: it also
needs the forms listed for `p = 7` and `p = 101` to be universal (only conjectural in the paper)
and no other form to exist. The problem asks only for finiteness (a bound or list is welcome but
not required), so main now states Conjecture 2 alone; `IsUniversal` and `table` are unchanged.
-/

namespace OMA.S_arxiv_1906_02538

/-- The diagonal form `a u^2 + b v^2 + c w^2` represents every number `k x + l`, `x ≥ 0`. -/
def IsUniversal (k l a b c : ℕ) : Prop :=
  ∀ x : ℕ, ∃ u v w : ℤ, (a : ℤ) * u ^ 2 + (b : ℤ) * v ^ 2 + (c : ℤ) * w ^ 2 = (k : ℤ) * x + l

/-- The conjectured complete list of tuples `(p, l, a, b, c)` with `a ≤ b ≤ c` (Conjecture 3).
It is not used in main, which states Conjecture 2 only. -/
def table : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 1, 1, 1, 2), (2, 1, 1, 2, 3), (2, 1, 1, 2, 4),
   (3, 1, 1, 1, 3), (3, 1, 1, 1, 6), (3, 1, 1, 3, 3), (3, 1, 1, 3, 9), (3, 1, 1, 6, 9),
   (3, 2, 1, 1, 3), (3, 2, 1, 1, 6), (3, 2, 2, 3, 3),
   (5, 1, 1, 2, 5), (5, 1, 1, 5, 10), (5, 2, 1, 2, 5), (5, 3, 1, 2, 5),
   (5, 4, 1, 2, 5), (5, 4, 1, 5, 10),
   (7, 1, 1, 2, 7), (7, 1, 1, 7, 14), (7, 2, 1, 2, 7), (7, 3, 1, 2, 7),
   (101, 98, 1, 2, 101)]

theorem main :
    {q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2 ∧ q.2 < q.1 ∧
        ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ IsUniversal q.1 q.2 a b c}.Finite := by
  sorry

end OMA.S_arxiv_1906_02538

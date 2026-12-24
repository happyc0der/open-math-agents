import Mathlib

/-!
# Quadratic uncertainty principle: AND needs 2^{Ω(n)} quadratic phases

Source: https://arxiv.org/abs/2305.10277 (Saeed Mehraban and Mehrdad Tahmasbi, Quadratic lower
bounds on the approximate stabilizer rank: a probabilistic approach, v4, Section 1.2).
Credit: @happyc0der

## The claim

The source, Section 1.2: the so-called quadratic uncertainty principle [FHH+14] is the conjecture
that in any exact decomposition of the AND function into the sum over j = 1, ..., r of
c_j (-1)^{Q_j(x_1, ..., x_n)} we need r ≥ 2^{Ω(n)}, where the Q_j are quadratic polynomials over
F_2 and c_j ∈ ℂ.

The original problem (Hamed Hatami, 2011, in Filmus, Hatami, Heilman, Mossel, O'Donnell, Sachdeva,
Wan and Wimmer, Real analysis in computer science: a collection of open problems, Simons
Institute, 2014): suppose q_1, ..., q_m : F_2^n → F_2 are polynomials of degree at most 2 and the
indicator function of (1, ..., 1) ∈ F_2^n, namely AND, is expressible as
AND(x) = c_1 (-1)^{q_1(x)} + ... + c_m (-1)^{q_m(x)} for some real numbers c_i. Hatami conjectures
that m ≥ 2^{Ω(n)} is necessary. Williams (Limits on representing Boolean functions by linear
combinations of simple functions, CCC 2018, Hypothesis 1) states it as: there is an ε > 0 such
that the AND function on n variables does not have SUM ∘ MOD2 ∘ AND2 circuits (real linear
combinations of parities of quadratic F_2-polynomials) of 2^{ε n} sparsity, the sparsity being
the number of terms. The problem page: let r(n) be the least r such that
AND_n(x) = c_1 (-1)^{q_1(x)} + ... + c_r (-1)^{q_r(x)} for all x ∈ F_2^n, with real (equivalently
complex) c_j and q_j : F_2^n → F_2 polynomials of degree at most 2; conjecture: r(n) ≥ 2^{ε n} for
some ε > 0 and all large n.

## What `main` states

There are ε > 0 and N such that for every n ≥ N and every r, if AND_n is a sum of r terms
c_j (-1)^{q_j(x)} as above, then 2^{ε n} ≤ r. This is the conjectured exponential lower bound.
A disproof of `main` shows that for every ε > 0 there are infinitely many n for which AND_n is a
sum of fewer than 2^{ε n} quadratic phases.

## Modelling choices

* F_2^n is `Fin n → ZMod 2`. AND_n (`andFun`) is the real-valued indicator of the all-ones vector:
  1 at (1, ..., 1) and 0 elsewhere. The Simons wording also writes AND : F_2^n → {-1, 1}; the
  ±1-valued version 1 - 2 AND changes the least number of terms by at most one (add or drop the
  constant phase), so the conjecture is the same.
* A polynomial of degree at most 2 over F_2 is an element of `MvPolynomial (Fin n) (ZMod 2)` with
  `totalDegree ≤ 2`, evaluated at x by `MvPolynomial.eval`. Constant and linear terms are allowed.
  Every function F_2^n → F_2 of degree at most 2 is such an evaluation, and every such evaluation
  has degree at most 2 as a function (replacing x_i^2 by x_i never raises the degree), so the
  phases are exactly those of the sources.
* The sign (-1)^{q(x)} is `(-1 : ℝ) ^ (q(x)).val`, where `ZMod.val` reads q(x) ∈ ZMod 2 as 0 or 1.
* The coefficients are real, as in Hatami's problem and on the problem page. The source allows
  complex c_j; this gives the same least r, since AND_n and every (-1)^{q(x)} are real-valued, so
  the real parts of a complex representation form a real representation with the same terms.
* The terms are indexed by `Fin r`. The q_j need not be distinct and some c_j may vanish; this
  does not change the least r. No representation has r = 0, since AND_n(1, ..., 1) = 1.
* r(n) ≥ 2^{Ω(n)} is read, as on the problem page, as: for some ε > 0, 2^{ε n} ≤ r(n) for all
  large n. `main` quantifies over all representations instead of naming the least r; the two are
  equivalent because a representation always exists (the Fourier expansion of AND_n uses the 2^n
  linear phases (-1)^{x_{i_1} + ... + x_{i_k}}). Each of the following variants is equivalent
  after shrinking ε: the strict inequality 2^{ε n} < r(n) for all large n, and the inequality
  2^{ε n} ≤ r(n) for all n (r(0) = 1, and r(n) ≥ 2 for n ≥ 1 since |AND_n| is not constant).

## Status

Open. Known lower bounds for AND are linear in n: Williams (CCC 2018, Appendix A) gives a proof by
Lovett, via the Chevalley-Warning theorem, that at least n/2 terms are needed, and the Simons list
records that Hatami can show that n terms are needed. With phases of degree at most 1, exactly 2^n
terms are needed and suffice. Super-linear lower bounds are known only for other functions:
Williams shows that for every k some function in NP needs Ω(n^k) quadratic phases, and Mehraban and
Tahmasbi prove an almost quadratic lower bound for approximate decompositions of a function in P.
-/

namespace OMA.S_quadratic_uncertainty_principle

open scoped BigOperators

/-- AND_n on F_2^n as a real-valued function: the indicator of the all-ones vector, equal to 1 at
(1, ..., 1) and to 0 at every other point. -/
def andFun (n : ℕ) (x : Fin n → ZMod 2) : ℝ :=
  if ∀ i, x i = 1 then 1 else 0

/-- `HasQuadPhaseRep n r`: for all x in F_2^n, AND_n(x) is the sum over j < r of
c_j (-1)^{q_j(x)}, with real coefficients c_j and polynomials q_j over F_2 in the n variables of
total degree at most 2. The value q_j(x) ∈ ZMod 2 is read as the natural number 0 or 1. -/
def HasQuadPhaseRep (n r : ℕ) : Prop :=
  ∃ (c : Fin r → ℝ) (q : Fin r → MvPolynomial (Fin n) (ZMod 2)),
    (∀ j, (q j).totalDegree ≤ 2) ∧
    ∀ x : Fin n → ZMod 2,
      andFun n x = ∑ j, c j * (-1 : ℝ) ^ (MvPolynomial.eval x (q j)).val

/-- The quadratic uncertainty principle: there are ε > 0 and N such that for every n ≥ N, every
representation of AND_n as a real linear combination of quadratic phases (-1)^{q(x)} has at least
2^{ε n} terms; equivalently, the least number r(n) of terms satisfies 2^{ε n} ≤ r(n). -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ,
    HasQuadPhaseRep n r → (2 : ℝ) ^ (ε * n) ≤ r := by
  sorry

end OMA.S_quadratic_uncertainty_principle

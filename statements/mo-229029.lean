import Mathlib

/-!
# How order of divisor with support at infinity is changed at reduction?

Source: https://mathoverflow.net/questions/229029
Credit: @happyc0der

The question (Maxim, MathOverflow, CC BY-SA) quotes Jing Yu, On Arithmetic of Hyperelliptic
Curves, page 5: The most interesting case is certainly the case k = Q and D ∈ Z[t]. To decide
whether there are non-constant units in Q[t, √D], one reduces the equation y^2 = D(t) modulo
various odd primes p. For all but finitely many p (namely those dividing the discriminant of
the polynomial D(t)), one obtains curve C_p over the finite field F_p. Given such a prime p of
good reduction. If the divisor class of ∞₊ - ∞₋ is of order n in Jac C, then unless p | n, the
t [that is, the class] is also of order n in Jac C_p. This fact follows from the theory of
reduction of abelian varieties.
The asker asks for a proof or a reference, and adds: C is a hyperelliptic curve over the base
field k = Q, D is a square free polynomial with deg D even, positive and the leading
coefficient of D is a square in k^×.

`main` states this claim itself: the question is a request for a proof or a reference for one
definite claim, and it has no answer. A disproof of `main` would refute the claim as formalized
here.

## The order of the class of ∞₊ - ∞₋ without Jacobians

Mathlib has no Jacobians of curves, so the order is expressed through the units of K[t, √D],
that is, through the polynomial Pell equation. This is the classical correspondence (going back
to Abel and Chebyshev) that underlies Yu's remark: non-constant units of Q[t, √D] exist exactly
when the class of ∞₊ - ∞₋ is torsion. Let K be a field of characteristic not 2 and D ∈ K[t]
squarefree of degree 2g + 2 ≥ 2 whose leading coefficient is a nonzero square s^2. The smooth
projective curve C with affine model y^2 = D(t) has exactly two points over t = ∞, the
K-rational points ∞₊ and ∞₋ (where y/t^(g+1) tends to s and to -s). The complement of these
two points is the smooth affine curve with coordinate ring R = K[t, y]/(y^2 - D), and R is
integrally closed.

1. A rational function on C whose divisor is supported on {∞₊, ∞₋} is regular and nowhere zero
   on the affine part, so it is a unit of R. A degree 0 divisor supported on {∞₊, ∞₋} is a
   multiple of ∞₊ - ∞₋.
2. An element A + B y of R (A, B ∈ K[t]) is a unit exactly when its norm A^2 - D B^2 lies in
   K^×. The unit is non-constant exactly when B ≠ 0.
3. If A^2 - D B^2 = c ∈ K^× with B ≠ 0, then deg A = g + 1 + deg B ≥ 1, and the divisor of
   A + B y is ± (deg A) (∞₊ - ∞₋). At one point at infinity the leading terms of A and B y add
   up, giving a pole of order deg A. At the other point they cancel, and since
   (A + B y)(A - B y) = c the function has a zero of order deg A there.

So the degrees deg A of the solutions (A, B, c) with B ≠ 0 and c ≠ 0 are exactly the positive
multiples of the order of the class of ∞₊ - ∞₋ in Pic^0(C) = (Jac C)(K), and there are no such
solutions when the class has infinite order. `infClassOrder D` is the least such degree. It is
the order of the class when this order is finite, and 0 when it is infinite (Lean's infimum of
the empty set of natural numbers is 0; no actual solution has degree 0). The order is the same
over K and over an algebraic closure, because (Jac C)(K) is a subgroup of the group of points
over the algebraic closure.

Only a nonzero constant norm is required, not norm 1. Over K, norm 1 would double the answer
whenever the fundamental unit has a non-square norm. Example: for D = t^2 + 1 over Q (genus 0,
so the order is 1) the unit t + √D has norm -1, and the least degree of a norm 1 solution over Q
is 2, given by 2t^2 + 1 + 2t √D. Over an algebraic closure c could be scaled to 1.

## Modelling choices

* D : ℤ[X]. Squarefree is meant in Q[t], as in the P.S. (D in k[t] with k = Q):
  `Squarefree (D.map (Int.castRingHom ℚ))`. Even positive degree: `Even D.natDegree` and
  `0 < D.natDegree`. Leading coefficient a square in Q^×: `IsSquare (D.leadingCoeff : ℚ)`; it is
  nonzero because D ≠ 0.
* The class of ∞₊ - ∞₋ has order n in Jac C: `0 < n` and
  `infClassOrder (D.map (Int.castRingHom ℚ)) = n`. (The hypothesis ¬ p ∣ n alone already rules
  out n = 0, which encodes infinite order.)
* p is an odd prime: `[Fact p.Prime]` and `p ≠ 2`. Good reduction: p divides neither the
  discriminant of D (Yu's description; `Polynomial.discr` is the usual discriminant, b^2 - 4ac
  in degree 2) nor the leading coefficient of D. Together these two conditions say that D mod p
  is squarefree of the same degree as D. Its leading coefficient is then a nonzero square in
  F_p, so C_p : y^2 = (D mod p)(t) is again a curve of the source's type, and its two points at
  infinity are the reductions of ∞₊ and ∞₋.
* Why p ∤ lc D is included. Yu's parenthetical names only the discriminant. But if p divides
  the leading coefficient, then D mod p has odd degree, the model y^2 = (D mod p)(t) has a
  single point at infinity, and the source's class of ∞₊ - ∞₋ on C_p is not defined. Without
  this hypothesis `main` would be false in a degenerate genus 0 case: D = 9t^2 + t and p = 3.
  There the discriminant is 1, the order over Q is n = 1 (the unit 18t + 1 + 6√D has norm 1),
  D mod 3 = t, and `infClassOrder` over F_3 is 0. In genus at least 1 the hypothesis costs
  nothing. If the order is finite, p is odd and p ∤ disc D, then p ∤ lc D: otherwise ∞₊ and ∞₋
  would reduce to the same point of the smooth model, and injectivity of reduction on torsion
  would make ∞₊ - ∞₋ principal, which is impossible in genus at least 1.
* The order on C_p is `infClassOrder (D.map (Int.castRingHom (ZMod p)))`, the same notion over
  K = F_p = `ZMod p`. The conclusion is that it equals n.
* Degrees 2 (genus 0) and 4 (genus 1) are allowed. The source calls C hyperelliptic, but it
  assumes only that deg D is even and positive.
* Yu's restriction p ∤ n is kept. For context: at an odd prime of good reduction the reduction
  map is injective on the torsion of the Jacobian (the kernel of reduction is a formal group,
  torsion-free because the ramification index 1 is less than p - 1). This is the standard
  argument for the claim, and it would give the conclusion even when p | n. `main` does not
  assert that stronger form.
-/

namespace OMA.S_mo_229029

open Polynomial

/-- For a field `K` and `D : K[X]`: the least degree of `A` over all `A, B : K[X]` with `B ≠ 0`
and `A ^ 2 - D * B ^ 2` a nonzero constant, that is, over the non-constant units `A + B √D` of
`K[t, √D]`. It is `0` when there is no such unit. When the characteristic of `K` is not 2 and `D`
is squarefree of even positive degree with a nonzero square leading coefficient, this is the
order of the divisor class of `∞₊ - ∞₋` in the Jacobian of the curve `y ^ 2 = D(t)`, and the
value `0` means that the class has infinite order (see the module docstring). -/
noncomputable def infClassOrder {K : Type*} [Field K] (D : K[X]) : ℕ :=
  sInf {m : ℕ | ∃ A B : K[X], B ≠ 0 ∧ (∃ c : K, c ≠ 0 ∧ A ^ 2 - D * B ^ 2 = C c) ∧
    A.natDegree = m}

/-- Jing Yu's claim. Let `D ∈ ℤ[t]` be squarefree over `ℚ`, of even positive degree, with
leading coefficient a square in `ℚ^×`, and suppose that the class of `∞₊ - ∞₋` on
`y ^ 2 = D(t)` has finite order `n`. If `p` is an odd prime of good reduction (`p` divides
neither the discriminant nor the leading coefficient of `D`) and `p ∤ n`, then the class of
`∞₊ - ∞₋` on `y ^ 2 = (D mod p)(t)` over `𝔽_p` also has order `n`. -/
theorem main : ∀ (D : ℤ[X]),
    Squarefree (D.map (Int.castRingHom ℚ)) →
    Even D.natDegree → 0 < D.natDegree →
    IsSquare (D.leadingCoeff : ℚ) →
    ∀ n : ℕ, 0 < n → infClassOrder (D.map (Int.castRingHom ℚ)) = n →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ¬ (p : ℤ) ∣ D.leadingCoeff → ¬ (p : ℤ) ∣ D.discr → ¬ p ∣ n →
      infClassOrder (D.map (Int.castRingHom (ZMod p))) = n := by
  sorry

end OMA.S_mo_229029

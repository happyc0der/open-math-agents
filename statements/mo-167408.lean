import Mathlib

/-!
# Rational cohomology of GL_3 of an elliptic curve minus a point over a finite field

Source: https://mathoverflow.net/questions/167408
Asked by Matthias Wendt (MathOverflow, 2014-05-17; CC BY-SA). Credit: @happyc0der

## The question

The question concerns S-arithmetic groups over function fields: Γ = G(k[C]) for a simple
Chevalley group G of rank r, a finite field k = F_q and a smooth affine curve C over k, with
k[C] ≅ O_{k(C),S}. By G. Harder (Die Kohomologie S-arithmetischer Gruppen über
Funktionenkörpern, Invent. Math. 42 (1977), 135-175) the only nonzero rational cohomology
groups of Γ are in degrees 0 and r|S|. The asker asks for formulas computing the rank of
H^{r|S|}(Γ, ℚ) from arithmetic or cohomological data of C: an explicit formula for the
multiplicity of the special representation in the discrete spectrum of
L^2(∏_{v ∈ S} G(K_v)/Γ), and the precise Gauss-Bonnet formula relating this rank to the
volume of ∏_{v ∈ S} G(K_v)/Γ, with that volume expressed through the quotient of the
Bruhat-Tits building and computed from data of C, together with literature on both.

As context he reports a test case (quoted): I looked at a specific example, where C is an
elliptic curve minus a k-rational point. I think I can compute the dimension of
H^2(GL_3(F_q[C]),ℚ) in this case: it is q^3, so depends only on the base field F_q and is
independent of the elliptic curve. He asks whether a representation-theoretic explanation
(the Steinberg representation of GL_3(F_q) has dimension q^3) or a Gauss-Bonnet formula
accounts for this rank and for its independence of the curve, and ends with (quoted): (Or
maybe, do representation-theoretic interpretations resp. Gauss-Bonnet formulas imply that my
dimension computation is wrong?)

## What `main` asserts

`main` is the asker's computation, read as the yes/no question whether it is correct: for
every finite field F with q elements, every elliptic curve E over F and every F-rational
point P of E, the rational cohomology H^2(GL_3(F[E ∖ P]); ℚ), with trivial coefficients, has
ℚ-dimension exactly q^3. `main` asserts that the computation is correct, as the asker
believes. A disproof of `main` shows that for some finite field and some such curve this
dimension is not q^3 (or is infinite), that is, that the computation is wrong.

Not formalized: the general questions (formulas for the rank of H^{r|S|}(Γ, ℚ), the
multiplicity of the special representation, the Gauss-Bonnet formula and the volume of the
quotient) and the requests to explain the test case by representation theory or by a
Gauss-Bonnet formula. They ask for formulas, references and explanations, not for the truth
of a stated proposition.

## Modelling choices

* Finite field: `F : Type` with `[Field F] [Fintype F]`, and q is `Fintype.card F`. Every
  finite field is isomorphic to one in `Type`, and everything in `main` is invariant under
  isomorphism.
* Elliptic curve minus a rational point: a Weierstrass curve `W` over F with `W.IsElliptic`
  (over a field: discriminant Δ ≠ 0), and F_q[C] is `W.toAffine.CoordinateRing`, that is
  F[X, Y]/(Y^2 + a₁XY + a₃Y - X^3 - a₂X^2 - a₄X - a₆). For an elliptic curve E over F and
  any P ∈ E(F), the pair (E, P) is an elliptic curve with origin P, and Riemann-Roch for the
  divisors nP gives a Weierstrass equation for E with P as its only point at infinity
  (Silverman, The Arithmetic of Elliptic Curves, III.3.1). Then E ∖ P is the affine curve
  W(x, y) = 0, whose ring of regular functions is F[X, Y]/(W). Conversely, if Δ ≠ 0 the
  projective closure of W(x, y) = 0 is an elliptic curve over F with the F-rational point
  [0 : 1 : 0] at infinity, and removing that point leaves the affine curve. So the quantifier
  over `W` ranges over exactly the curves C of the source, up to isomorphism. General
  Weierstrass equations (with a₁ and a₃) cover characteristics 2 and 3. In the notation of
  the question S = {P} is a single place, and r|S| = 2 for GL_3 (semisimple rank 2).
* GL_3(F_q[C]) is `Matrix.GeneralLinearGroup (Fin 3) R` for R the ring above: the group of
  units of the ring of 3 × 3 matrices over R, i.e. the matrices whose determinant is a unit
  of R, as an abstract group.
* Rational cohomology: H^2(Γ,ℚ) in the source is group cohomology with coefficients in ℚ
  with trivial Γ-action, as in Harder's results on rational cohomology. In Lean it is
  `groupCohomology (Rep.trivial ℚ Γ ℚ) 2`. Mathlib defines `groupCohomology` as the
  cohomology of the complex of inhomogeneous cochains (all functions Γ^n → ℚ), which for
  every group, finite or not, computes Ext over ℤ[Γ] from ℤ to ℚ, that is H^n(Γ; ℚ).
* dim_ℚ is `Module.finrank ℚ`, which is 0 on an infinite-dimensional space. Since q^3 ≥ 8,
  the equation finrank = q^3 also asserts that H^2 is finite-dimensional.
* The independence of the elliptic curve is part of the claim: `main` quantifies over all F
  and all W.

## Status (not used in the statement)

There are no answers on MathOverflow. The asker later stated this value as Corollary 4.3 of
his note M. Wendt, Homology of GL_3 of function rings of elliptic curves, arXiv:1501.02613:
for k = F_q, dim_ℚ H_2(GL_3(k[C]), ℚ) = q^3, where C is an elliptic curve with a rational
point O removed. Over ℚ, H^2(Γ; ℚ) is the dual of H_2(Γ; ℚ), so this is the value in `main`.
The note describes the quotient of the Bruhat-Tits building by GL_3(k[C]): it has the
homotopy type of a suspension of the spherical building of GL_3(k) (Theorem 4.1 there),
whose reduced homology is the Steinberg module of GL_3(k), of dimension q^3. The vertex
stabilizers are automorphism groups of vector bundles on the complete curve (Section 2
there), which are finite over a finite field, so by the standard argument for actions on
contractible complexes with finite stabilizers the rational (co)homology of GL_3(k[C]) is
that of the quotient. The later preprint arXiv:1609.08278 of the same author recalls this
homotopy type as its Theorem 3.1 from a work listed there as in preparation, describes
arXiv:1501.02613v1 as a preliminary note without proofs, and calls the question of a
Gauss-Bonnet formula the unanswered MO-question 167408 (Appendix C). So `main` is expected
to be true.
-/

namespace OMA.S_mo_167408

/-- The asker's computation, asserted to be correct. For every finite field F with
q = `Fintype.card F` elements and every Weierstrass curve W over F with nonzero discriminant
(an elliptic curve E over F with an F-rational point P placed at infinity, so that the
coordinate ring F[X, Y]/(W(X, Y)) is the ring of regular functions on C = E ∖ P), the
rational group cohomology H^2(GL_3(F[C]); ℚ), with trivial coefficients, has ℚ-dimension
q^3. A disproof of `main` shows the computation wrong. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic],
      Module.finrank ℚ
          (groupCohomology
            (Rep.trivial ℚ (Matrix.GeneralLinearGroup (Fin 3) W.toAffine.CoordinateRing) ℚ) 2) =
        Fintype.card F ^ 3 := by
  sorry

end OMA.S_mo_167408

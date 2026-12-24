import Mathlib

/-!
# Formal smoothness for henselian thickening

Source: https://mathoverflow.net/questions/464465
Asked by ALi1373 (MathOverflow, 2024-02-19; CC BY-SA). Credit: @happyc0der

## The question

Assume that (A, I) is a henselian pair over R and X is a smooth R-scheme. Can we say that
X(A) → X(A/I) is surjective? The asker knows that this is true if X is affine (or even
quasi-projective) or if (A, I) is local henselian, and is not sure about the general case.
Here X(B) is the set of R-morphisms Spec B → X, for an R-algebra B (the convention made
explicit in the restatement on Left to Solve).

## What `main` states

`main` asserts the affirmative answer, with no hypothesis on X beyond smoothness (X need
not be affine, quasi-projective, quasi-compact, separated or quasi-separated): for every
commutative ring R, every R-algebra A with an ideal I such that (A, I) is a henselian pair,
every scheme X with a smooth morphism p : X ⟶ Spec R, and every morphism
s : Spec (A/I) ⟶ X over Spec R, there is a morphism t : Spec A ⟶ X over Spec R whose
composite with Spec (A/I) ⟶ Spec A is s. A disproof of `main`, that is such data for which
s has no such extension t, answers no.

## Modelling choices

* R and A are commutative rings in `Type`, and X is in `Scheme.{0}`. The question has no
  universe content; universe 0 keeps both a proof and a disproof simple.
* The R-scheme structure of X is the morphism p. For an R-algebra B, X(B) is the set of
  morphisms u : Spec B ⟶ X with u ≫ p equal to Spec of the structure map
  `algebraMap R B`. The map X(A) → X(A/I) is composition with Spec of the quotient map
  A → A/I, and its surjectivity is spelled out: every s in X(A/I) is the image of some t in
  X(A). The R-algebra structure on A/I is the Mathlib instance, which is definitionally the
  composite R → A → A/I.
* Henselian pair: Mathlib's `HenselianRing A I`. It asks that I is contained in the
  Jacobson radical of A, and that for every monic f in A[T] and every a in A with f(a) in I
  and f'(a) a unit modulo I, there is a root b of f with b - a in I. The definition used in
  the restatement on Left to Solve (Stacks 09XE: I is contained in the Jacobson radical, and
  every factorization of a monic polynomial modulo I into coprime monic factors lifts to a
  factorization into monic polynomials over A) is equivalent, by Stacks 09XI
  (Lemma 15.11.6): criterion (5) there (Gabber) is the case a = 1 of the Mathlib condition,
  and criterion (2) there, applied to the standard étale A-algebra A[T]/(f) localized at f',
  gives the Mathlib condition.
* Smooth R-scheme: Mathlib's `Smooth p`. It asks that for all affine opens U of Spec R and
  V of X with V inside the preimage of U, the ring map from the sections over U to the
  sections over V is formally smooth and of finite presentation. This is the usual notion
  of a smooth morphism (Stacks 01V5 together with Stacks 00TN); in particular X is locally
  of finite presentation over R, and nothing more is assumed about X.

Controls, checked in Lean in scratch files (not part of this statement): the lifting
property of `main` holds for X = Spec R (with the identity) and for the affine line over R,
for every ideal I; the hypotheses are met by a non-local henselian pair, the power series
ring ℤ[[x]] with the ideal (x), together with the smooth affine line over ℤ; and the lifting
fails for the multiplicative group over ℤ with A = ℤ and I = 5ℤ, which is not a henselian
pair (the unit 2 of ℤ/5 is not the image of a unit of ℤ), so the henselian hypothesis is
used.

## Status (from the comments on the question; not checked in Lean)

The question has no posted answer. Marc Hoyois comments that the claim holds when X is
quasi-separated, citing Proposition A.0.4 of Elmanto, Hoyois, Khan, Sosnilo and Yakerson,
Modules over algebraic cobordism (arXiv:1908.02162), and suspects that quasi-separatedness
might be necessary. Laurent Moret-Bailly comments that the general case is Proposition 6.1.1
of K. Česnavičius, Problems about torsors over regular rings (arXiv:2201.06424, published in
Acta Mathematica Vietnamica). Part (a) of that proposition states that X(A) → X(A/I) is
surjective for every henselian pair (A, I) and every smooth A-algebraic space X that is
quasi-separated or a scheme; the version over R follows by base change of X to A. So the
expected answer, and the direction of `main`, is yes.
-/

namespace OMA.S_mo_464465

open AlgebraicGeometry CategoryTheory

/-- For a henselian pair (A, I) over a commutative ring R and a smooth morphism
p : X ⟶ Spec R, every morphism s : Spec (A/I) ⟶ X over Spec R extends along
Spec (A/I) ⟶ Spec A to a morphism t : Spec A ⟶ X over Spec R. In other words, the map
X(A) → X(A/I) on R-points is surjective. -/
theorem main :
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A) [HenselianRing A I]
      (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of R)) [Smooth p]
      (s : Spec (CommRingCat.of (A ⧸ I)) ⟶ X),
      s ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ I))) →
      ∃ t : Spec (CommRingCat.of A) ⟶ X,
        t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) ∧
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t = s := by
  sorry

end OMA.S_mo_464465

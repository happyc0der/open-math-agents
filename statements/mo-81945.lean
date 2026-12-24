import Mathlib

/-!
# Equal Frobenius traces at almost all primes imply isogeny

Source: https://mathoverflow.net/questions/81945
Asked by Tommaso Centeleghe (MathOverflow, 2011-11-26; CC BY-SA). Credit: @happyc0der

## The question

Title: How does one get that for elliptic curves A, B over a number field, a_𝔩 = b_𝔩 implies
that the curves are isogenous?

Body, closely paraphrased: Let K be a number field, and let A and B be two elliptic curves over
K. For a nonzero prime ideal 𝔩 of K, outside a finite set of primes, let a_𝔩 and b_𝔩 be the
usual error terms N(𝔩) + 1 - #Ā_𝔩(𝒪/𝔩) and N(𝔩) + 1 - #B̄_𝔩(𝒪/𝔩) respectively (here N is the
absolute norm and X̄_𝔩 denotes the reduction of the curve X at a good place 𝔩; the source
writes the point count without #). It is well known that the collection of these error terms
determines the K-isogeny class of the curve considered. The asker is missing how the proof of
this fact goes. By Faltings' isogeny theorem it is enough to show that Hom_{G_K}(T_p(A), T_p(B))
is nonzero for some prime p. The assumption that the error terms of A and B coincide for almost
all primes of K makes the G_K-representations T_p(A) ⊗ ℚ_p and T_p(B) ⊗ ℚ_p locally isomorphic
at almost all primes of K, and the asker asks how to get that they are globally isomorphic, and
hence that Hom_{G_K}(T_p(A), T_p(B)) ≠ 0. If the representations came from an automorphic form,
the asker sees that the strong multiplicity one result of J-L (Jacquet-Langlands) would finish
the argument, and asks how to complete it otherwise.

The question has no answers. Its eight comments (2011-11-26/27) sketch the standard proof.
Joël: the two representations are unramified and locally isomorphic at almost all primes, so
their Frobenius traces agree there; the representations are continuous and the Frobenius
elements are dense in the Galois group (Chebotarev density theorem), so the two characters are
equal, and being irreducible the representations are isomorphic. ACL: in the CM case they need
not be irreducible, but they are semisimple (Faltings; for elliptic curves already Serre,
Abelian l-adic representations and elliptic curves, IV-15, Proposition), so equal traces still
give isomorphic representations; Joël agrees, having forgotten that K need not be ℚ. Kevin
Buzzard: the automorphic argument of the last paragraph of the question needs care, since in
the CM case the representations may be reducible, and a non-cuspidal automorphic representation
of GL(2) is not in general determined, even up to isomorphism, by all but finitely many of its
local factors. The asker asks ACL to confirm that in the CM case V_p is still irreducible when
the CM field F is not contained in K (looking at a prime of K inert in KF), and agrees with
Kevin Buzzard that the automorphic argument is unnecessary. Chandan Singh Dalawat points to
MathOverflow 10251 (A local-to-global principle for isogeny). None of the comments changes the
claim, which is a known theorem.

Sketch of the standard proof. Fix a prime p. The actions of G_K on V_p(A) = T_p(A) ⊗ ℚ_p and on
V_p(B) are unramified outside a finite set S of primes (the primes of bad reduction and the
primes above p), and for 𝔩 outside S the trace of a Frobenius element at 𝔩 is a_𝔩, resp. b_𝔩.
By the Chebotarev density theorem the Frobenius elements at the primes outside any finite set
are dense in the Galois group of the maximal extension of K unramified outside S, so the two
traces agree on all of G_K. Both representations are semisimple (Faltings, 1983), hence
isomorphic, and Faltings' isogeny theorem then gives a nonzero homomorphism A → B defined over
K, which is an isogeny.

## What `main` states

`main` asserts the claim of the title, in the direction the asker wants proved: if
a_𝔩 = b_𝔩 for all but finitely many nonzero primes 𝔩 of 𝒪_K, then A and B are isogenous over
K. The hypothesis is the one in the body (the error terms coincide for almost all primes),
which is weaker than equality at every prime of good reduction. The converse (isogenous curves
have the same error terms) is not part of the question and is not stated. A disproof of `main`
would answer no.

## Modelling choices

* K is a number field (`[Field K] [NumberField K]`). An elliptic curve over K is a Weierstrass
  curve over K with invertible discriminant (`WeierstrassCurve K` with `IsElliptic`), with
  origin the point at infinity; every elliptic curve over K has such a model.
* The nonzero prime ideals 𝔩 of 𝒪_K are `HeightOneSpectrum (𝓞 K)`; all but finitely many is
  the cofinite filter on them.
* `traceFrob W 𝔩` is the source's error term a_𝔩, computed as in Mathlib's
  `WeierstrassCurve.localPolynomial` (the local factor of `WeierstrassCurve.LFunction`): base
  change W to the completion K_𝔩, take a minimal Weierstrass model over its valuation ring 𝒪_𝔩
  (`WeierstrassCurve.minimal`), reduce it to the residue field κ(𝔩) of 𝒪_𝔩
  (`WeierstrassCurve.reduction`), and set traceFrob W 𝔩 = #κ(𝔩) + 1 - #(points of the
  reduction over κ(𝔩)), the points (`Affine.Point`) being the point at infinity and the
  nonsingular affine points. The field κ(𝔩) is canonically 𝒪_K/𝔩, so #κ(𝔩) = N(𝔩). When W has
  good reduction at 𝔩 the reduction is an elliptic curve over κ(𝔩), all its points are
  nonsingular, and traceFrob W 𝔩 = a_𝔩; the count does not depend on the chosen minimal model.
  At the finitely many primes of bad reduction the value is junk.
* The hypothesis is traceFrob A 𝔩 = traceFrob B 𝔩 for all but finitely many 𝔩. Each curve has
  bad reduction at only finitely many primes, so this is equivalent to a_𝔩 = b_𝔩 for all but
  finitely many of the primes at which both curves have good reduction, which is the hypothesis
  of the source: the junk values do not matter. The term N(𝔩) + 1 is the same for both curves,
  so the hypothesis says equivalently that the two reductions have the same number of points.
* Isogenous over K. Mathlib has no isogenies of elliptic curves, so `IsogenousOver A B` says
  that there is a K-algebra homomorphism from the function field K(B) of B to the function
  field K(A) of A (`Affine.FunctionField`, the fraction field of the affine coordinate ring
  K[x, y]/(W(x, y)), which is the function field of the smooth projective curve). This is
  equivalent to the existence of a nonzero isogeny A → B defined over K:
  - every K-algebra homomorphism of fields is injective, and for smooth projective curves over
    the perfect field K the K-embeddings K(B) → K(A) are exactly the pullbacks ψ^* of the
    nonconstant morphisms ψ : A → B defined over K (Silverman, The Arithmetic of Elliptic
    Curves, Theorem II.2.4);
  - for such ψ the point Q = ψ(O) lies in B(K), and composing ψ with the translation by -Q, an
    automorphism of the curve B defined over K, gives a nonconstant morphism A → B defined over
    K that sends O to O, that is a nonzero isogeny over K (Silverman, Section III.4: an isogeny
    is a morphism sending O to O, and two curves are isogenous if there is a nonconstant one);
  - conversely a nonzero isogeny φ : A → B over K gives the K-embedding φ^* : K(B) → K(A).
  In the source isogenous means isogenous over K, as the error terms determine the K-isogeny
  class. Isogeny is symmetric (dual isogeny), so the order of A and B in `IsogenousOver A B` is
  not essential.
-/

namespace OMA.S_mo_81945

open IsDedekindDomain NumberField

universe u

/-- The error term a_𝔩 = N(𝔩) + 1 - #W̄_𝔩(𝒪_K/𝔩) of a Weierstrass curve W over the number field
K at a nonzero prime 𝔩 of 𝒪_K. It is computed from a minimal model of W over the completion
K_𝔩 and its reduction to the residue field of the valuation ring of K_𝔩, exactly as the
coefficient a in Mathlib's `WeierstrassCurve.localPolynomial`. It is the source's a_𝔩 at the
primes of good reduction and junk at the finitely many primes of bad reduction. -/
noncomputable def traceFrob {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (𝔩 : HeightOneSpectrum (𝓞 K)) : ℤ :=
  let R := 𝔩.adicCompletionIntegers K
  let W' := (W.baseChange (𝔩.adicCompletion K)).minimal R
  (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 - Nat.card (W'.reduction R).toAffine.Point

/-- A and B are isogenous over K: there is a K-algebra homomorphism from the function field
K(B) to the function field K(A). For elliptic curves this means that there is a nonconstant
morphism A → B defined over K, equivalently a nonzero isogeny A → B defined over K (see the
module docstring). -/
def IsogenousOver {K : Type*} [Field K] (A B : WeierstrassCurve K) : Prop :=
  Nonempty (B.toAffine.FunctionField →ₐ[K] A.toAffine.FunctionField)

/-- If two elliptic curves over a number field K have the same error terms a_𝔩 at all but
finitely many nonzero primes 𝔩 of 𝒪_K, then they are isogenous over K. -/
theorem main : ∀ {K : Type u} [Field K] [NumberField K] (A B : WeierstrassCurve K)
    [A.IsElliptic] [B.IsElliptic],
    (∀ᶠ 𝔩 in Filter.cofinite, traceFrob A 𝔩 = traceFrob B 𝔩) → IsogenousOver A B := by
  sorry

end OMA.S_mo_81945

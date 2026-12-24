import Mathlib

/-!
# Does the first singular cohomology of an ACM surface vanish?

Source: https://mathoverflow.net/questions/83809
Credit: @happyc0der

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The question (Matteo Varbaro, December 2011; TeX simplified)

Let I ⊂ S = ℂ[x_0, …, x_n] be a graded ideal such that depth(S/I) ≥ 3, and let X^h denote the
analytic space associated to X = Proj(S/I). Is it true that H^1_Sing(X^h) = 0?
The answer is yes if X is smooth: in fact, in this case, if H^1_Sing(X^h) ≠ 0, then the Hodge
decomposition would give H^1(X, O_X) = H^2_{S_+}(S/I)_0 ≠ 0, a contradiction to the fact that
depth(S/I) ≥ 3. However, what can we say if X is singular?

Conventions fixed by the asker in the comments:
* H^1_Sing means singular cohomology over ℂ, that is with coefficients in ℂ (he adds that it
  agrees with the sheaf cohomology of the constant sheaf ℂ on X^h).
* H^i_{S_+} is local cohomology with support in the irrelevant ideal S_+ = (x_0, …, x_n), and
  depth(S/I) ≥ 3 means H^i_{S_+}(S/I) = 0 for i = 0, 1, 2.
* The title says ACM surface only because it is shorter (the case dim(S/I) = depth(S/I) = 3);
  the question asked is the general one above.

## Modelling choices

* S is `MvPolynomial (Fin (n + 1)) ℂ`, for every natural number n.
* Graded ideal: homogeneous for the standard grading (each x_i of degree 1), via Mathlib's
  `Ideal.IsHomogeneous` for the grading `MvPolynomial.homogeneousSubmodule`; equivalently, I
  contains every homogeneous component of each of its elements.
* depth(S/I) ≥ 3: exactly the asker's definition, with Mathlib's `localCohomology` (the direct
  limit over t of Ext^i_S(S/J^t, M)) for J = S_+ = `Ideal.span (Set.range X)` and M the S-module
  S/I. By Grothendieck's theorem this is the usual depth ≥ 3 (an S/I-regular sequence of length 3
  in S_+) when I ≠ S; for I = S it holds and X is empty.
* X^h: singular cohomology only sees the underlying topological space of X^h, which is the zero
  locus of I in ℂP^n with the classical (Euclidean) topology; nilpotents in S/I do not change it.
  ℂP^n is Mathlib's projectivization of ℂ^{n+1} (nonzero vectors up to nonzero scalars) with the
  quotient topology of ℂ^{n+1} minus the origin, and the zero locus has the subspace topology.
  A point is in the zero locus when its chosen representative vector is a common zero of all of I;
  for a homogeneous ideal I this does not depend on the representative.
* H^1(X^h; ℂ): the first cohomology of the cochain complex Hom_ℂ(C_•(X^h; ℂ), ℂ), where C_• is
  Mathlib's singular chain complex with coefficients in ℂ (free on the singular simplices). This
  is singular cohomology with complex coefficients; the cochain construction
  `ChainComplex.linearYonedaObj` is the one Mathlib uses to compute Ext and group cohomology.
  The vanishing H^1 = 0 is `IsZero` in `ModuleCat ℂ`.

## Direction and status

`main` asserts the positive answer: H^1(X^h; ℂ) = 0 for every such I, in particular when X is
singular. A disproof of `main` answers the question negatively.
In the thread, one answer proves H^1(X, O_X) = 0 (a commenter points out that this does not
answer the question, and the answerer agrees in an addendum); another quotes a theorem of Ogus
(Amer. J. Math. 97 (1975), Theorem 4.9): H^1(X, ℂ) = 0 for a local complete intersection
X ⊂ ℂP^n of dimension d and codimension r with d - r ≥ 1; the asker says he can prove the
complete intersection case. The asker's later paper (M. Varbaro, Cohomological and projective
dimensions, Compositio Math. 149 (2013) 1203-1210, arXiv 1204.3280) shows, inside the proof of
its Theorem 3.5, that H^1(X^h; ℤ) = 0, hence H^1(X^h; ℂ) = 0, whenever depth(S/I) ≥ 3
(exponential sequence and H^1(X, O_X) = H^2_{S_+}(S/I)_0 = 0).
-/

namespace OMA.S_mo_83809

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

/-- I is a graded (homogeneous) ideal of S = ℂ[x_0, …, x_n] for the standard grading, in the sense
of Mathlib's `Ideal.IsHomogeneous` with the grading of `MvPolynomial` by total degree. -/
def IsHomogeneousIdeal (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- The irrelevant ideal S_+ = (x_0, …, x_n) of S = ℂ[x_0, …, x_n]. -/
noncomputable def irrelevantIdeal (n : ℕ) : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  Ideal.span (Set.range MvPolynomial.X)

/-- depth(S/I) ≥ 3 in the asker's sense: the local cohomology modules H^i_{S_+}(S/I) vanish for
i = 0, 1, 2 (Mathlib's `localCohomology`, applied to S/I as an S-module). -/
def DepthAtLeastThree (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  ∀ i < 3, IsZero ((localCohomology (irrelevantIdeal n) i).obj
    (ModuleCat.of (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (n + 1)) ℂ ⧸ I)))

/-- The classical topology on ℂP^n = `Projectivization ℂ (Fin (n + 1) → ℂ)`: the quotient
topology, coinduced by the projection from the nonzero vectors of ℂ^{n+1} (with the subspace
topology of the Euclidean topology on ℂ^{n+1}). -/
noncomputable instance projectiveSpaceTopology (n : ℕ) :
    TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

/-- The zero locus of I in ℂP^n: the points whose chosen representative vector is a common zero
of all polynomials in I. For a homogeneous ideal this does not depend on the representative. -/
def zeroLocus (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    Set (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  {p | ∀ f ∈ I, MvPolynomial.eval p.rep f = 0}

/-- The singular cochain complex of Y with coefficients in ℂ: in degree k, the ℂ-linear maps from
C_k(Y; ℂ) (Mathlib's singular chains with coefficients in ℂ) to ℂ, with the dual differential. -/
noncomputable def singularCochains (Y : TopCat.{0}) : CochainComplex (ModuleCat.{0} ℂ) ℕ :=
  (((singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)).obj Y).linearYonedaObj
    ℂ (ModuleCat.of ℂ ℂ)

/-- Singular cohomology H^k(Y; ℂ) with complex coefficients. -/
noncomputable def singularCohomology (k : ℕ) (Y : TopCat.{0}) : ModuleCat.{0} ℂ :=
  (singularCochains Y).homology k

/-- Positive answer: for every graded ideal I of ℂ[x_0, …, x_n] with depth(S/I) ≥ 3, the first
singular cohomology with complex coefficients of X^h (the zero locus of I in ℂP^n with the
classical topology) vanishes. -/
theorem main :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
      IsHomogeneousIdeal n I → DepthAtLeastThree n I →
        IsZero (singularCohomology 1 (TopCat.of (zeroLocus n I))) := by
  sorry

end OMA.S_mo_83809

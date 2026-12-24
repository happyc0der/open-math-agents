import Mathlib

/-!
# Lifting morphism of smooth projective curves

Source: https://mathoverflow.net/questions/421454
Asked by Jędrzej Garnek (MathOverflow, 2022-04-30; CC BY-SA). Credit: @happyc0der

## The question

Let R be a complete DVR with residue field k. Let f_k : X → Y be a finite, separable morphism
of smooth projective curves over k. Suppose we are given a smooth lift 𝒴/R of Y. Does there
exist a smooth curve 𝒳/R lifting X and a finite morphism f : 𝒳 → 𝒴 which lifts f_k?

The asker says that the answer is positive by a more general result proved with patching
(Proposition 5.2 of Q. Liu, Reduction and lifting of finite covers of curves, Proceedings of the
2003 Workshop on Cryptography and Related Mathematics, Chuo University, 161-180), and asks
whether it is obvious for some reason, for example by infinitesimal deformation theory; Liu
refers to SGA 1, III.5.6, which treats the case where both lifts are given.

The thread has no answers. In the comments, Piotr Achinger notes that, treating X as a
Y-scheme, the obstruction to deforming X over a given deformation of Y lies in
Ext²(L_{X/Y}, O_X), and that X → Y is flat lci for curves, so L_{X/Y} is easy to compute.
Jason Starr adds that the claim can be proved by infinitesimal deformation theory, though not
automatically: the Frobenius morphism does not lift once the genus is > 1, and the computation
uses that L_{X/Y} is equivalent to a torsion sheaf. The other three comments, two by Ariyan
Javanpeykar and one by Nicolas Hemelsoet, concern the link to Liu's survey; Hemelsoet gives
its title.

## What `main` states

The positive answer. For every complete discrete valuation ring R with residue field k, all
smooth projective curves X and Y over k, every finite generically étale k-morphism fk : X → Y,
every smooth projective curve 𝒴 over R and every isomorphism eY of its special fiber with Y
over k, there are a scheme 𝒳 and a finite morphism f : 𝒳 → 𝒴 such that 𝒳, with structure
map f ≫ t, is a smooth projective curve over R, together with an isomorphism eX of the special
fiber of 𝒳 with X over k under which the special fiber of f is fk. A disproof of `main` would
answer the question negatively.

## Modelling choices

* R : Type u with `IsDomain`, `IsDiscreteValuationRing` and
  `IsAdicComplete (IsLocalRing.maximalIdeal R) R` (complete and separated for the adic topology
  of the maximal ideal). The residue field is k = `IsLocalRing.ResidueField R`, and
  `closedPointMap R : Spec k ⟶ Spec R` is induced by the residue map. The special fiber of a
  scheme over R is its pullback along `closedPointMap R`, with `pullback.snd` as structure map
  over k.
* A smooth projective curve over a ring A (here A = k or A = R) is a scheme with a morphism a to
  Spec A such that `SmoothOfRelativeDimension 1 a` holds and a factors through a closed
  immersion into projective space Proj A[x_0, ..., x_m] over Spec A (`ProjectiveOver`, the
  definition of the merged statement mo-130575). Curves need not be connected or nonempty.
  This does not change the problem: the empty case is trivial (take 𝒳 empty), the connected
  components of 𝒴 correspond to those of its special fiber Y because 𝒴 is proper over the
  complete local ring R, so the problem splits over the connected components of X, and the
  deformation argument sketched below does not use connectedness anyway.
* Finite is `IsFinite`. Separable is `GenericallyEtale`: fk is étale on a dense open
  subscheme of X. For a finite morphism of smooth curves over k this is equivalent to
  separability of the function field of each component of X over the function field of the
  component of Y that it maps onto: such a morphism is flat, it is étale at the generic point of
  a component exactly when that extension is finite separable, and the étale locus is open.
  Separability cannot be dropped: as Jason Starr remarks in the comments, the Frobenius
  morphism does not lift once the genus is > 1 (see the Status section).
* fk is a morphism over k: fk ≫ sY = sX.
* A smooth lift of Y is a smooth projective curve 𝒴 over R, with structure map t, together with
  an isomorphism eY from its special fiber to Y over k. Projectivity is the usual convention
  for lifts of projective curves; for a smooth proper curve over the complete ring R it is
  automatic: an ample line bundle on Y lifts to all thickenings since H² vanishes on a curve,
  it algebraizes by Grothendieck existence, and the result is ample over R because it is ample
  on the closed fiber. So nothing is lost.
* The structure map of 𝒳 is f ≫ t, so f is a morphism over R by construction. The conclusion
  also asks 𝒳 to be projective over R. This is automatic, since 𝒳 is finite over the
  projective 𝒴, and makes 𝒳 a lift in the same sense as 𝒴.
* f lifts fk: `eX.hom ≫ fk = specialFiberMap f t ≫ eY.hom`, where `specialFiberMap f t` is the
  base change of f along `closedPointMap R`. The equation `eX.hom ≫ sX = pullback.snd _ _`
  says that eX is an isomorphism over k; it also follows from the previous one by composing
  with sY.
* All rings and schemes live in one universe u.

## Status

Answered yes, per the asker, by Liu's Proposition 5.2 (formal patching). The deformation
argument sketched in the comments by Piotr Achinger and Jason Starr, in more detail: fk is
finite flat, and deforming X as a finite flat scheme over the thickenings 𝒴 ⊗ R/m^(n+1) of Y
is unobstructed. The obstruction lies in Ext²(L_{X/Y}, O_X), and since fk is generically étale
the cotangent complex L_{X/Y} is quasi-isomorphic to the torsion sheaf Ω_{X/Y}, so this group
is H¹(X, Ext¹(Ω_{X/Y}, O_X)) = 0 (finite support). Grothendieck existence on the proper 𝒴
algebraizes the resulting coherent algebra, and flatness, smoothness and relative dimension one
spread from the special fiber because every point of a proper R-scheme specializes into the
special fiber. Generic étaleness is what makes L_{X/Y} a torsion sheaf, and Starr's example,
the Frobenius morphism, shows that this hypothesis (`GenericallyEtale`) cannot be dropped: if k
has characteristic p > 0 and R has characteristic 0, a lift of the relative Frobenius
X → X^(p) of a curve X of genus g > 1 would restrict, on generic fibers, to a finite map of
degree p between curves of genus g in characteristic 0, which the Riemann-Hurwitz formula
rules out.

## Not stated here

The asker's side questions, whether the answer is obvious and whether the obstruction theory of
SGA 1, III.5.6 for given lifts can be used, concern proof methods; `main` states only the
lifting claim.

## Checks (in scratch files)

* Étale morphisms, identities included, are generically étale; `closedPointMap R` is not, since
  it is not flat.
* If fk is an isomorphism, the trivial witness 𝒳 = 𝒴 with f the identity satisfies the
  conclusion. Conversely, any witness in which f is an isomorphism forces fk to be one, so this
  witness fails as soon as X and Y are not isomorphic.
* The candidate 𝒳 = X, mapped into the special fiber of 𝒴, is excluded by smoothness: a
  nonempty scheme mapped to Spec R through the closed point is never flat over R.
* The p-adic integers satisfy the hypotheses on R. X = Y = P¹ over k, fk the identity and
  𝒴 = P¹ over R satisfy the remaining hypotheses (not checked in Lean, which lacks smoothness
  of projective space).
-/

namespace OMA.S_mo_421454

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/-- The morphism `a : X ⟶ Spec A` factors through a closed immersion into projective space
`Proj A[x_0, ..., x_m]` over `Spec A` (as in the merged statement mo-130575). -/
def ProjectiveOver {A : Type u} [CommRing A] {X : Scheme.{u}}
    (a : X ⟶ Spec (CommRingCat.of A)) : Prop :=
  ∃ (m : ℕ),
    letI := MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := A)
    let P := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A
    ∃ i : X ⟶ Proj P, IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero P ≫ Spec.map (CommRingCat.ofHom (algebraMap A (P 0))) = a

/-- `f` is étale on a dense open subscheme of its source. For a finite morphism of smooth
curves over a field this means that the extensions of function fields are separable. -/
def GenericallyEtale {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ U : X.Opens, Dense (U : Set X) ∧ Etale (U.ι ≫ f)

/-- The inclusion `Spec k ⟶ Spec R` of the closed point, induced by the residue map. -/
abbrev closedPointMap (R : Type u) [CommRing R] [IsLocalRing R] :
    Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/-- The special fiber of a morphism `f : X ⟶ Y` of schemes over `R`, where `X` has structure
map `f ≫ b`: the base change of `f` along `closedPointMap R`. -/
def specialFiberMap {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ Spec (CommRingCat.of R)) :
    pullback (f ≫ b) (closedPointMap R) ⟶ pullback b (closedPointMap R) :=
  pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- Lifting a finite separable morphism of smooth projective curves over the residue field of a
complete discrete valuation ring `R` to a given smooth projective lift `𝒴` of its target: there
is a smooth projective curve `𝒳` over `R` with special fiber `X` and a finite morphism
`f : 𝒳 ⟶ 𝒴` whose special fiber is `fk`. -/
theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (X Y : Scheme.{u})
      (sX : X ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField R)))
      (sY : Y ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField R)))
      [SmoothOfRelativeDimension 1 sX] [SmoothOfRelativeDimension 1 sY],
      ProjectiveOver sX → ProjectiveOver sY →
      ∀ (fk : X ⟶ Y) [IsFinite fk], fk ≫ sY = sX → GenericallyEtale fk →
      ∀ (𝒴 : Scheme.{u}) (t : 𝒴 ⟶ Spec (CommRingCat.of R)) [SmoothOfRelativeDimension 1 t],
      ProjectiveOver t →
      ∀ (eY : pullback t (closedPointMap R) ≅ Y),
      eY.hom ≫ sY = pullback.snd t (closedPointMap R) →
      ∃ (𝒳 : Scheme.{u}) (f : 𝒳 ⟶ 𝒴) (eX : pullback (f ≫ t) (closedPointMap R) ≅ X),
        SmoothOfRelativeDimension 1 (f ≫ t) ∧ ProjectiveOver (f ≫ t) ∧ IsFinite f ∧
        eX.hom ≫ sX = pullback.snd (f ≫ t) (closedPointMap R) ∧
        eX.hom ≫ fk = specialFiberMap f t ≫ eY.hom := by
  sorry

end

end OMA.S_mo_421454

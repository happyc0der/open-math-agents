import Mathlib

/-!
# Fibered surfaces degenerating to Frobenius

Source: https://mathoverflow.net/questions/335877
Asked by pozio (MathOverflow, 2019-07-10; CC BY-SA). Credit: @happyc0der

## The question

Let R be a DVR with algebraically closed, positive characteristic residue field k. Let
X → Spec(R) and C → Spec(R) be smooth projective morphisms of relative dimension 2 and 1
respectively. Is there an example of a morphism of R-schemes f : X → C such that
f_* O_X = O_C and on the central fiber f_k factors through an iterate of the k-linear
Frobenius F^e : C_k → C_k?

The thread has no answers and no comments.

## What `main` states

The positive answer: there are a discrete valuation ring R whose residue field k is
algebraically closed of characteristic p > 0, a smooth projective R-scheme C of relative
dimension 1, a nonempty smooth projective R-scheme X of relative dimension 2, a morphism of
R-schemes f : X → C with f_* O_X = O_C, and some e ≥ 1 such that the special fiber
f_k : X_k → C_k factors through the e-th iterate of Frobenius on C_k. A disproof of `main`
would answer the question negatively: no such example exists over any such R.

## Modelling choices

* Reading. Is there an example is read as an existence question about the whole
  configuration, R included. The site restatement asks for an explicit example, or a proof
  that none exists, which is the same reading.
* R : Type with `IsDomain` and `IsDiscreteValuationRing`. The residue field is
  k = `IsLocalRing.ResidueField R`, with `IsAlgClosed k` and `CharP k p` for a prime p.
  Nothing is assumed about the characteristic of the fraction field of R (equal and mixed
  characteristic are both allowed, as in the source).
* A smooth projective morphism of relative dimension n to Spec R is a morphism
  a : Y ⟶ Spec R with `SmoothOfRelativeDimension n a` and `ProjectiveOver a`: a factors
  through a closed immersion into projective space Proj R[x_0, ..., x_m] over Spec R (the
  definition of the merged statement mo-130575). Over the noetherian affine base Spec R this
  is the usual notion of a projective morphism.
* The structure map of X is f ≫ sC, where sC is the structure map of C, so f is a morphism
  of R-schemes by construction. This loses nothing: for an R-morphism the structure map of X
  is f followed by that of C.
* `Nonempty X` is added. The source does not say it, but the empty scheme is smooth and
  projective of every relative dimension, and X = C = ∅ would satisfy all other conditions
  (checked in scratch), which would make the question vacuous. Once X is nonempty, its image in
  Spec R is open (X is flat of finite presentation) and closed (X is proper), hence all of the
  connected Spec R, so the special fiber X_k is nonempty too.
* f_* O_X = O_C means that the comparison map O_C → f_* O_X is an isomorphism of sheaves of
  rings, that is, `f.app U : Γ(C, U) ⟶ Γ(X, f⁻¹ U)` is an isomorphism for every open U of C.
* Central fiber. `closedPointMap R : Spec k ⟶ Spec R` is induced by the residue map. The
  special fibers are the pullbacks X_k and C_k along it (X with structure map f ≫ sC), and
  f_k = `specialFiberMap f sC` is the base change of f (the helpers of the statement
  mo-421454).
* Frobenius. Mathlib has no Frobenius morphism of schemes, so `FactorsThroughFrobeniusPow p e g`
  spells out g = F_Z^e ∘ h for some morphism of schemes h : Y ⟶ Z, where F_Z is the absolute
  Frobenius of the characteristic p scheme Z: the identity on the underlying space and the
  p-th power on sections. Concretely, h has the same underlying continuous map as g, and for
  all opens U of Z and V ⊆ g⁻¹ U and every section s over U, the restriction of g^#(s) to V
  equals the p^e-th power of that of h^#(s). A morphism of schemes is determined by its
  underlying map and its maps on sections (`Scheme.Hom.ext`), so this is exactly the
  factorization. A scratch check: for any F : Z ⟶ Z that is the identity on points and the
  p^e-th power on sections, the predicate with witness h holds if and only if g = h ≫ F.
* k-linear versus absolute Frobenius. Since k is perfect, C_k is the Frobenius twist
  C'^(p^e) of C' = C_k ⊗ k along the inverse of the p^e-th power map of k, and the k-linear
  Frobenius F^e : C' → C'^(p^e) = C_k equals F_{C_k}^e ∘ σ⁻¹, where σ : C_k → C' is the
  projection, an isomorphism of schemes. So f_k factors through the k-linear Frobenius exactly
  when it factors through the absolute Frobenius F_{C_k}^e (the lift is then automatically
  k-linear). The source writes this map as an endomorphism F^e : C_k → C_k, which is the
  absolute Frobenius after identifying C' with C_k through σ.
* Iterate. Some e ≥ 1 is asked, as in the source; e = 0 would hold for every f (checked in
  scratch). Since F^e = F ∘ F^(e-1), factoring through F^e with e ≥ 1 implies factoring
  through F itself, so this is the same as asking for e = 1.
* X_k is smooth over k, hence reduced. For a reduced source the factorization is equivalent
  to the weaker looking condition that every pulled back section is a p^e-th power (p^e-th
  roots are then unique), so either formulation gives the same statement.
* All rings and schemes live in the lowest universe. This is harmless for an existence
  question: the natural candidates, such as R = k[[t]] with k an algebraic closure of F_p,
  live there.

## Status

Unanswered on MathOverflow. A sketch, not from the thread and not checked in detail,
suggests that the answer is yes in equal characteristic. Take R = k[[t]] and an elliptic
curve E over R with ordinary generic fiber and supersingular special fiber. The morphism
ι = (F, V) : E^(p) → A = E^(p^2) ×_R E (relative Frobenius and Verschiebung) is a closed
immersion on the generic fiber, where ker F is infinitesimal and ker V is étale, but has
kernel α_p on the special fiber, where ker F = ker V. Let C be the Néron model of the
elliptic curve A_η / ι(E^(p)_η), which has good reduction because it is isogenous to E_η,
and let f : A → C extend the quotient map. The kernel K of f is flat and proper over R with
H⁰(K, O_K) = R, which gives f_* O_A = O_C, and its special fiber has multiplicity p along
the image of ι_k by specialization of cycles. So f_k factors through a purely inseparable
isogeny of degree p onto C_k, which is a k-linear Frobenius. If this is right, `main` holds
with X = A.
-/

namespace OMA.S_mo_335877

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

/-- `g : Y ⟶ Z` factors through the `e`-th iterate of the absolute Frobenius of `Z`, that is,
`g = F_Z^e ∘ h` for some morphism of schemes `h : Y ⟶ Z`. As `F_Z^e` is the identity on the
underlying space and the `p ^ e`-th power on sections, this says that `h` has the same
underlying continuous map as `g` and that on sections `g` is `h` followed by `s ↦ s ^ (p ^ e)`.
For a scheme `Z` of characteristic `p` this is the usual notion. -/
def FactorsThroughFrobeniusPow (p e : ℕ) {Y Z : Scheme.{u}} (g : Y ⟶ Z) : Prop :=
  ∃ h : Y ⟶ Z, h.base = g.base ∧
    ∀ (U : Z.Opens) (V : Y.Opens) (hh : V ≤ h ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)),
      h.appLE U V hh s ^ (p ^ e) = g.appLE U V hg s

/-- Fibered surfaces degenerating to Frobenius: there are a discrete valuation ring `R` with
algebraically closed residue field of characteristic `p > 0`, smooth projective `R`-schemes `X`
(nonempty, relative dimension 2) and `C` (relative dimension 1), a morphism of `R`-schemes
`f : X ⟶ C` with `f_* O_X = O_C`, and `e ≥ 1` such that the special fiber of `f` factors through
the `e`-th iterate of Frobenius of the special fiber of `C`. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R),
      IsAlgClosed (IsLocalRing.ResidueField R) ∧
      ∃ p : ℕ, p.Prime ∧ CharP (IsLocalRing.ResidueField R) p ∧
      ∃ (X C : Scheme.{0}) (sC : C ⟶ Spec (CommRingCat.of R)) (f : X ⟶ C),
        Nonempty X ∧
        SmoothOfRelativeDimension 2 (f ≫ sC) ∧ ProjectiveOver (f ≫ sC) ∧
        SmoothOfRelativeDimension 1 sC ∧ ProjectiveOver sC ∧
        (∀ U : C.Opens, IsIso (f.app U)) ∧
        ∃ e : ℕ, 1 ≤ e ∧ FactorsThroughFrobeniusPow p e (specialFiberMap f sC) := by
  sorry

end

end OMA.S_mo_335877

import Mathlib

/-!
# MathOverflow 379367

Source: https://mathoverflow.net/questions/379367

If an algebraic space admits a monomorphism to an affine scheme, must
it be a scheme? No quasi-separatedness or other finiteness hypothesis
is imposed on the monomorphism. A comment states that the question
is not known.

Following the post, an algebraic space is a functor from schemes
(equivalently, from affine schemes) that is an étale sheaf, for which
the pullback of any two maps from schemes is a scheme, and which
admits an étale surjection from a scheme. Contrary to Knutson's
convention, quasi-separatedness is not required.

Correction: an earlier version asked for `Epi π` in the presheaf
category, which forces every `T`-point of `F` to lift globally to `Y`.
The post only asks for an étale surjection, that is, surjective after
base change to schemes, or equivalently surjective étale-locally. The
condition is now that `π` is locally surjective for the étale topology
(an epimorphism of étale sheaves); given the other conditions this is
the same as every base change `Y ×_F T ⟶ T` being surjective.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_379367

universe u

/-- The unique scheme morphism corresponding to a morphism of
representable étale presheaves. -/
noncomputable def schemeHomOfYoneda {P T : Scheme.{u}}
    (φ : yoneda.obj P ⟶ yoneda.obj T) : P ⟶ T :=
  Yoneda.fullyFaithful.preimage φ

/-- The pullback of any two morphisms from schemes into `F` is
representable by a scheme. -/
def HasRepresentableSchemePullbacks (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∀ (A B : Scheme.{u}) (f : yoneda.obj A ⟶ F) (g : yoneda.obj B ⟶ F),
    ∃ (P : Scheme.{u}), Nonempty (yoneda.obj P ≅ pullback f g)

/-- There is an étale surjection from a scheme onto `F`: a sheaf
epimorphism `yoneda.obj Y ⟶ F` (locally surjective for the étale
topology) such that every pullback along a map from a scheme is
(representable by) an étale morphism of schemes. -/
def HasEtaleSchemeCover (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∃ (Y : Scheme.{u}) (π : yoneda.obj Y ⟶ F),
    Presheaf.IsLocallySurjective Scheme.etaleTopology π ∧
      ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P : Scheme.{u})
        (e : yoneda.obj P ≅ pullback π h),
        Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h))

/-- An algebraic space, in the sense of the post (no
quasi-separatedness). -/
def IsAlgebraicSpace (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  Presheaf.IsSheaf Scheme.etaleTopology F ∧
    HasRepresentableSchemePullbacks F ∧
      HasEtaleSchemeCover F

/-- `F` is represented by a scheme. -/
def IsRepresentableByScheme (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (X : Scheme.{u}), Nonempty (F ≅ yoneda.obj X)

/-- `F` admits a monomorphism to an affine scheme. -/
def HasMonoToAffine (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (A : CommRingCat.{u}) (i : F ⟶ yoneda.obj (Scheme.Spec.obj (op A))),
    Mono i

/-- If an algebraic space admits a monomorphism to an affine scheme,
is it a scheme? -/
theorem main :
    ∀ (F : Scheme.{u}ᵒᵖ ⥤ Type u)
      [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)],
      IsAlgebraicSpace F → HasMonoToAffine F → IsRepresentableByScheme F := by
  sorry

end OMA.S_mo_379367

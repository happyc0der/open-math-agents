import Mathlib

/-!
# MathOverflow 450198

Source: https://mathoverflow.net/questions/450198

Let `F : A ⥤ B` be an exact functor of Grothendieck abelian categories.
If `F` preserves injective objects, does the induced exact functor
`K(A) ⥤ K(B)` send K-injective complexes to K-injective complexes?

K-injectivity is a property of cochain complexes (equivalently, of
objects of the homotopy category): a complex `L` is K-injective if
every morphism from an acyclic complex into `L` is homotopic to zero.
The functor on complexes is `F.mapHomologicalComplex (ComplexShape.up ℤ)`.

Universe correction: `A` and `B` are now large categories, `Type (u + 1)` with
`Category.{u}` and `IsGrothendieckAbelian.{u}`, as for `ModuleCat.{u} R`. The previous
version left the five universes `w v u v' u'` free; at `w = v' = u' = 0` the category `B`
is small and complete, hence thin (Freyd), so all its objects are zero and the statement
held trivially there, which made a negative answer impossible to prove as a disproof.
Every Grothendieck abelian category is equivalent to one of this large form
(Gabriel-Popescu), so the question asked is unchanged.
-/

open CategoryTheory CategoryTheory.Limits CochainComplex

namespace OMA.S_mo_450198

universe u

/-- If an exact functor of Grothendieck abelian categories preserves
injective objects, does it send K-injective cochain complexes to
K-injective ones? -/
theorem main :
    ∀ {A : Type (u + 1)} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
      {B : Type (u + 1)} [Category.{u} B] [Abelian B] [IsGrothendieckAbelian.{u} B]
      (F : A ⥤ B) [PreservesFiniteLimits F] [PreservesFiniteColimits F],
      (∀ (X : A), Injective X → Injective (F.obj X)) →
        ∀ (L : CochainComplex A ℤ),
          IsKInjective L →
            IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) := by
  sorry

end OMA.S_mo_450198

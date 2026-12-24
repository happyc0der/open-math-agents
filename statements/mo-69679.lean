import Mathlib

/-!
# Tensor product of categorified R-modules

Source: https://mathoverflow.net/questions/69679
Credit: @happyc0der

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The source (Martin Brandenburg, MathOverflow question 69679, 2011)

Let R be a commutative ring. A categorification of the concept of an R-module might be a
R-linear cocomplete category (there are some reasons for this). For R-modules, we can define their
tensor product as a classifying object of the R-bilinear maps on the product and it exists. My
question is now if we can do the same thing for R-linear cocomplete categories.

Question. Let C, D, E be R-linear cocomplete categories. A functor C × D → E is called R-bilinear
if it is cocontinuous and R-linear in each variable. We get a 2-functor Bilin(C × D, -) from
R-linear cocomplete categories to categories. Is it 2-representable?

I've already tried to imitate the usual construction of the tensor product of R-modules, but the
details do not work out. I'm pretty sure that it does work somehow and I would be glad if someone
could explain this in detail.

## The thread

There are no answers. The comments:
* T. Johnson-Freyd finds R-linear cocomplete categories too large and prefers R-linear locally
  presentable categories, where the tensor product exists (an exercise in Adámek–Rosický;
  Chirvasitu–Johnson-Freyd, arXiv:1105.3104). The asker replies that one may alternatively
  impose cardinality bounds such as those of Lurie's answer to MathOverflow question 66827.
* I. López Franco reads 2-representable as bi-representable and says such questions are answered
  at the end of Kelly's book Basic concepts of enriched category theory. Its Section 6.5 treats
  only small F-cocomplete categories for a small set F of indexing types, not large cocomplete
  categories.
* D. Ben-Zvi points to MathOverflow question 23278 on tensor products of abelian categories; the
  asker replies that Deligne's construction there uses the abelian structure.
Later, Brandenburg's thesis (arXiv:1410.1716, Remark 5.1.21) says only that a tensor product of
cocomplete categories is expected, and that the construction is possible for locally presentable
categories and for categories with κ-small colimits.

## What `main` states

The positive answer, which the asker expects: for every commutative ring `R` and all `R`-linear
cocomplete categories `C`, `D` there are an `R`-linear cocomplete category `T` and an `R`-bilinear
functor `U : C × D ⥤ T` such that for every `R`-linear cocomplete category `E`, precomposition
with `U` (`G ↦ U ⋙ G`) is an equivalence of categories `Hom_c(T, E) ≃ Bilin(C × D, E)`.
A disproof of `main` (some `R`, `C`, `D` with no such `T`) answers no.

## Modelling choices

1. `R`-linear category, as in the site brief (enriched in `R`-modules): `[Preadditive X]` and
   `[Linear R X]`, so hom groups are `R`-modules and composition is `R`-bilinear. Cocomplete:
   `HasColimits X`, all small colimits.
2. Size. Every category has objects in `Type (v + 1)` and hom types in `Type v`
   (`Category.{v}`): locally small, with colimits over all small index categories
   (`J : Type v`, `Category.{v} J`), the classical meaning of cocomplete. The ring is
   `R : Type v`, a set in this convention (a ring or a category in a smaller universe can be
   lifted with ULift). The object universe is not a free parameter `u`, because the instances
   `u ≤ v` are degenerate: a category whose objects and homs are small and which has all small
   colimits is thin (Freyd), and a thin `R`-linear category has only zero objects, so the answer
   there is a trivial yes and a universe-polymorphic `main` could never be disproved.
3. 1-cells (`IsCocontLinear`): cocontinuous `R`-linear functors, i.e. Mathlib's
   `Functor.Additive` and `Functor.Linear R` (each map on hom modules is `R`-linear) together
   with `PreservesColimits` (all small colimits). 2-cells: all natural transformations, the
   morphisms of Mathlib's functor category.
4. `R`-bilinear (`IsBilinear`): for all objects `c`, `d` the functors `F(-, d)`, which is
   `Prod.sectL C d ⋙ F`, and `F(c, -)`, which is `Prod.sectR c D ⋙ F`, are cocontinuous and
   `R`-linear. `Bilin(C × D, E)` is the full subcategory of `C × D ⥤ E` on these functors, with
   all natural transformations. Functors `C × D ⥤ E` that are `R`-linear in each variable are
   the `R`-linear functors out of the `R`-linear tensor product of `C` and `D` (Brandenburg,
   thesis, Prelim. 2.1 item 16), so this is the enriched notion.
5. 2-representable. Brandenburg's terminology (thesis, Prelim. 2.1 item 8) calls bicategories
   2-categories, pseudofunctors 2-functors and bilimits 2-limits, and López Franco's comment reads
   the word the same way; so 2-representable means: there is `T` with equivalences
   `Hom_c(T, E) ≃ Bilin(C × D, E)` pseudonatural in `E` (the site brief: equivalences natural
   in `E`). Strict representability (isomorphisms of categories) is not intended: the known
   tensor products (Kelly, (6.24) in Section 6.5; locally presentable categories) are universal
   up to equivalence of hom categories. By bicategorical Yoneda such a family is isomorphic to
   precomposition with `U`, the image of the identity of `T`; conversely precomposition with a
   fixed bilinear `U` is strictly natural in `E`, and a pseudonatural transformation whose
   components are equivalences is an equivalence. So 2-representability says exactly that
   precomposition with some bilinear `U` is an equivalence for every `E`.
6. The equivalence is written out as the three fields of Mathlib's `Functor.IsEquivalence` for
   `G ↦ U ⋙ G`: faithful and full (`α ↦ whiskerLeft U α` is bijective on natural transformations
   `G ⟶ H` between 1-cells `T ⥤ E`) and essentially surjective (every bilinear `F` is isomorphic
   to `U ⋙ G` for a 1-cell `G`). Precomposition lands in `Bilin` (a composite of 1-cells is a
   1-cell), and the morphisms and isomorphisms of the full subcategory `Bilin` are those of
   `C × D ⥤ E`.
7. Ordinary versus enriched. A cocomplete `R`-linear category is tensored over `Mod(R)`
   (thesis, Prelim. 2.1 item 15), so ordinary small colimits give all enriched small colimits,
   `R`-linear functors preserving ordinary colimits are the enriched cocontinuous functors, and
   natural transformations between `R`-linear functors are automatically enriched.

Not included: the cardinality bounds (local presentability, or κ-small colimits) that the asker
allows as an alternative in a comment; under such bounds a tensor product is known to exist (see
the thread).
`main` states the question as posed and as the site brief states it: a construction for all
`C`, `D`, or a pair `C`, `D` with no representing object.
-/

namespace OMA.S_mo_69679

open CategoryTheory Limits

universe v

/-- An `R`-linear functor between `R`-linear categories: additive (Mathlib's `Functor.Additive`)
and `R`-linear on every hom module (Mathlib's `Functor.Linear R`). -/
def IsLinearFunctor (R : Type*) [CommRing R] {X Y : Type (v + 1)} [Category.{v} X]
    [Category.{v} Y] [Preadditive X] [Preadditive Y] [Linear R X] [Linear R Y]
    (G : X ⥤ Y) : Prop :=
  G.Additive ∧ Functor.Linear R G

/-- A 1-cell of the 2-category: an `R`-linear functor preserving all small colimits
(a cocontinuous `R`-linear functor, an object of `Hom_c(X, Y)`). -/
def IsCocontLinear (R : Type*) [CommRing R] {X Y : Type (v + 1)} [Category.{v} X]
    [Category.{v} Y] [Preadditive X] [Preadditive Y] [Linear R X] [Linear R Y]
    (G : X ⥤ Y) : Prop :=
  IsLinearFunctor R G ∧ PreservesColimits G

/-- `F : C × D ⥤ E` is `R`-bilinear: cocontinuous and `R`-linear in each variable separately,
i.e. `F(-, d) = Prod.sectL C d ⋙ F` and `F(c, -) = Prod.sectR c D ⋙ F` are 1-cells for all
objects `c` and `d`. -/
def IsBilinear (R : Type*) [CommRing R] {C D E : Type (v + 1)} [Category.{v} C]
    [Category.{v} D] [Category.{v} E] [Preadditive C] [Preadditive D] [Preadditive E]
    [Linear R C] [Linear R D] [Linear R E] (F : C × D ⥤ E) : Prop :=
  (∀ d : D, IsCocontLinear R (Prod.sectL C d ⋙ F)) ∧
    (∀ c : C, IsCocontLinear R (Prod.sectR c D ⋙ F))

/-- Positive answer: for every commutative ring `R` and all `R`-linear cocomplete categories `C`,
`D`, the 2-functor `E ↦ Bilin(C × D, E)` is 2-representable: there are an `R`-linear cocomplete
`T` and a bilinear `U : C × D ⥤ T` such that, for every `R`-linear cocomplete `E`, precomposition
with `U` is an equivalence `Hom_c(T, E) ≃ Bilin(C × D, E)`, i.e. it is fully faithful (first
conjunct) and essentially surjective onto the bilinear functors (second conjunct). -/
theorem main :
    ∀ (R : Type v) [CommRing R] (C D : Type (v + 1)) [Category.{v} C] [Category.{v} D]
      [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] [HasColimits C]
      [HasColimits D],
      ∃ (T : Type (v + 1)) (_ : Category.{v} T) (_ : Preadditive T) (_ : Linear R T)
        (_ : HasColimits T) (U : C × D ⥤ T), IsBilinear R U ∧
        ∀ (E : Type (v + 1)) [Category.{v} E] [Preadditive E] [Linear R E] [HasColimits E],
          (∀ G H : T ⥤ E, IsCocontLinear R G → IsCocontLinear R H →
            Function.Bijective (fun α : G ⟶ H => Functor.whiskerLeft U α)) ∧
          (∀ F : C × D ⥤ E, IsBilinear R F →
            ∃ G : T ⥤ E, IsCocontLinear R G ∧ Nonempty (U ⋙ G ≅ F)) := by
  sorry

end OMA.S_mo_69679

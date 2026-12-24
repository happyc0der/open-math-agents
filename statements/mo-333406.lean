import Mathlib

/-!
# Abelian varieties with rank 0 over each global field

Source: https://mathoverflow.net/questions/333406
Asked by Asvin (MathOverflow, 2019-06-06). Credit: @happyc0der

## The question

For each global field `K`, can we always find an Abelian variety `A` with `A(K)` rank `0`?
By Lang-Neron, Mordell Weil is also true for finite type fields (fields finitely generated over
their prime field). Can we also find Abelian varieties over these fields with rank `0`?

The question has no answers and no comments on MathOverflow.

## What `main` states

`main` asserts the affirmative answer to both questions, as a conjunction:
(1) for every global field `K` there is an abelian variety `A` over `K` of positive dimension
whose Mordell-Weil group `A(K)` has rank `0`;
(2) the same holds for every field `K` that is finitely generated over its prime field.
Every global field is finitely generated over its prime field, so (2) implies (1); both are
stated to mirror the two questions of the source. A disproof of `main`, that is a field of the
relevant kind over which every positive-dimensional abelian variety has a rational point of
infinite order, answers no.

## Modelling choices

* Global field: a number field (Mathlib's `NumberField`: characteristic zero and
  finite-dimensional over `ℚ`), or a finite extension of `𝔽_q(t)` for some finite field `𝔽_q`,
  i.e. some algebra structure of `K` over `RatFunc Fq` with `K` finite-dimensional over it
  (Mathlib's `FunctionField Fq K`). The finite field is taken in `Type`; every finite field has a
  copy there.
* Finitely generated over the prime field: some finite subset `s` of `K` generates `K` as a field
  (`Subfield.closure s = ⊤`). Every subfield contains the prime field, so this is finite
  generation over the prime field (the finite type fields of the source).
* Abelian variety over `K`: the Stacks convention (Tag 03RO), also used in
  `Mathlib.AlgebraicGeometry.Group.Abelian`: a group scheme over `K` whose structure morphism is
  proper and geometrically integral. Group schemes over `K` are group objects of `Over (Spec K)`
  with its cartesian monoidal structure (fibre products over `Spec K`). We use bundled
  commutative group objects (`CommGrp`). This loses nothing: a proper geometrically integral
  group scheme over a field is commutative (Mathlib's
  `AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`, Stacks Tag 0BFD).
  Smoothness is automatic for such group schemes and is not imposed separately.
* Positive dimension: `0 < topologicalKrullDim A.X.left`. The source does not say it, but the
  trivial abelian variety `Spec K` (dimension `0`, with `A(K) = 0` of rank `0`) would make the
  question trivial, so the asker means `A ≠ 0`. For an abelian variety, dimension `0` is the same
  as being trivial.
* `A(K)`: the morphisms in `Over (Spec K)` from the terminal object (`Spec K` over itself) to `A`,
  that is the sections of the structure morphism, i.e. the `K`-rational points, with the group
  law induced by the group object structure (Mathlib's `Hom.commGroup`).
* Rank: the `ℤ`-module rank (`Module.rank ℤ`) of `A(K)` written additively, which is
  `dim_ℚ (A(K) ⊗ ℚ)`. Rank `0` is the same as every point of `A(K)` having finite order. Since
  `A(K)` is finitely generated for all fields considered here (Mordell-Weil, Lang-Néron), it is
  also the same as `A(K)` being finite.
* `K` lives in an arbitrary universe `u`, and the schemes over `Spec K` in the same universe.

## Background (not from the source, not checked in Lean)

* Number fields: B. Mazur and K. Rubin, Ranks of twists of elliptic curves and Hilbert's tenth
  problem (Invent. Math., 2010; arXiv:0904.3709), Theorem 1.1: for every number field `K`
  there is an elliptic curve `E` over `K` with `E(K) = 0`. They say it settles an open question
  mentioned to them by Poonen.
* Global function fields: a constant abelian variety that is absolutely simple of dimension
  larger than the genus of the curve (such varieties exist over every field by Howe and Zhu,
  2002) has only constant rational points over the function field, hence finitely many. This
  standard argument was not checked against a published source.
* So part (1) of `main` is expected to be true. Part (2) is plausibly true by similar arguments,
  but this has not been checked.
-/

namespace OMA.S_mo_333406

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

/-- A global field: a number field, or a finite extension of the rational function field
`𝔽_q(t)` over some finite field `𝔽_q`. -/
def IsGlobalField (K : Type u) [Field K] : Prop :=
  NumberField K ∨
    ∃ (Fq : Type) (_ : Field Fq) (_ : Finite Fq) (_ : Algebra (RatFunc Fq) K), FunctionField Fq K

/-- `K` is finitely generated over its prime field: a finite subset generates `K` as a field. -/
def IsFinitelyGeneratedOverPrimeField (K : Type u) [Field K] : Prop :=
  ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤

/-- Schemes over `Spec K`, with the cartesian monoidal structure given by fibre products. -/
abbrev SchemeOver (K : Type u) [Field K] := Over (Spec (CommRingCat.of K))

/-- An abelian variety over `K`: a (commutative) group scheme over `K` whose structure morphism
is proper and geometrically integral. -/
def IsAbelianVariety {K : Type u} [Field K] (A : CommGrp (SchemeOver K)) : Prop :=
  IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

/-- The group `A(K)` of `K`-rational points: sections of the structure morphism of `A`, that is
morphisms over `Spec K` from the terminal object `Spec K` to `A`. -/
abbrev RationalPoints {K : Type u} [Field K] (A : CommGrp (SchemeOver K)) : Type u :=
  𝟙_ (SchemeOver K) ⟶ A.X

/-- The Mordell-Weil rank of `A`: the `ℤ`-module rank of `A(K)`, written additively. -/
noncomputable def mordellWeilRank {K : Type u} [Field K] (A : CommGrp (SchemeOver K)) :
    Cardinal.{u} :=
  Module.rank ℤ (Additive (RationalPoints A))

/-- Every global field, and more generally every field finitely generated over its prime field,
carries a positive-dimensional abelian variety whose Mordell-Weil group has rank `0`. -/
theorem main :
    (∀ (K : Type u) [Field K], IsGlobalField K →
      ∃ A : CommGrp (SchemeOver K), IsAbelianVariety A ∧ 0 < topologicalKrullDim A.X.left ∧
        mordellWeilRank A = 0) ∧
    (∀ (K : Type u) [Field K], IsFinitelyGeneratedOverPrimeField K →
      ∃ A : CommGrp (SchemeOver K), IsAbelianVariety A ∧ 0 < topologicalKrullDim A.X.left ∧
        mordellWeilRank A = 0) := by
  sorry

end OMA.S_mo_333406

import Mathlib

/-!
# Cohomological Flatness in degree 0

Source: https://mathoverflow.net/questions/61289 (asked by Lars, tag ag.algebraic-geometry)
Credit: @happyc0der

## The question

The asker writes (closely quoted, LaTeX simplified): Let `f : X → S` be a proper, flat, finite
type morphism of noetherian schemes. `f` is called cohomologically flat in degree 0 if formation
of `f_* 𝒪_X` commutes with base change along any morphism `T → S`.

1. Now let `f` be a proper, flat, finite type morphism of noetherian schemes, and additionally
   require that `f` has reduced geometric fibers. Then it follows from rather complicated results
   in EGA III.2 (specifically 7.8.6) that `f` is cohomologically flat in degree 0. First question:
   is there a more elementary proof of this fact, possibly bypassing heavy cohomological
   machinery?
2. If in addition `f` also has integral geometric fibers, then for every `T → S` the canonical
   map `𝒪_T → f_{T,*} 𝒪_{X_T}` is an isomorphism, where the subscript `T` denotes the objects
   base changed along `T`. For a proof see e.g. Kleiman, The Picard Scheme, solution to
   Exercise 3.11, which also uses heavy cohomological machinery. Second question: is there a more
   elementary proof of this fact?

## What is stated

`main` states the two facts themselves, as a conjunction:

* (1) if every geometric fibre of `f` is reduced, then `f` is cohomologically flat in degree 0;
* (2) if moreover every geometric fibre of `f` is integral, then for every `g : T ⟶ S` the
  canonical map `𝒪_T → (f_T)_* 𝒪_{X_T}` is an isomorphism.

Not formalized: the request for more elementary proofs that bypass heavy cohomological machinery.
It is a condition on the method of proof and has no counterpart in a Lean statement; any Lean
proof of `main` is in particular a proof of both facts. This follows the merged precedents
mo-381253, mo-260235, mo-255343 and mo-410354, which also state the known fact behind a request
for an elementary proof.

Status: both facts are known theorems (EGA III.2 7.8.6 for (1), Kleiman's solution of his
Exercise 3.11 for (2), as the question says). The question asks only for new proofs; it has no
answers on MathOverflow. Its only comment (Keerthi Madapusi, 11 April 2011) remarks that the
second fact follows immediately from the first, and that the commenter knows no proof avoiding
the fact that `Rf_* 𝒪_X` is locally quasi-isomorphic to a perfect complex (a bounded complex of
locally free modules of finite rank); assuming this, the commenter says, the proof is quite
elementary, and the commenter has notes on it on a personal webpage. This does not change what
is stated: both facts are kept in `main`, as in the question.

## Conventions and modelling choices

* Schemes are Mathlib's `Scheme.{u}`. The base change `T` ranges over all schemes in the same
  universe as `X` and `S` (Lean cannot quantify over all universes at once). As in the question,
  `T` is arbitrary: it need not be noetherian, of finite type over `S`, or affine.
* Noetherian scheme: `IsNoetherian` (locally noetherian and quasi-compact), for both `X` and `S`.
* Proper: `IsProper` (separated, universally closed, locally of finite type). Flat: `Flat`.
  Finite type is part of these hypotheses: `IsProper f` has `LocallyOfFiniteType f` as a parent,
  and `UniversallyClosed f` gives `QuasiCompact f` (a Mathlib instance). A separate
  `LocallyOfFiniteType f` binder would be flagged as redundant by Mathlib's overlapping instance
  linter.
* Reduced (integral) geometric fibres: Mathlib's `GeometricallyReduced f`
  (`GeometricallyIntegral f`), which asks that for every field `K` (in universe `u`) and every
  morphism `Spec K ⟶ S` the fibre product `X ×_S Spec K` is reduced (integral). This is the
  classical condition that the fibres over all geometric points (spectra of algebraically closed
  fields) are reduced (integral): Mathlib's condition contains those fields, and conversely
  reducedness and irreducibility descend along the faithfully flat surjective map
  `X ×_S Spec K̄ → X ×_S Spec K`, where an algebraic closure `K̄` of `K` exists in universe `u`.
  Integral includes nonempty (Mathlib's `IsIntegral`, matching the usual convention that
  irreducible spaces are nonempty), so in (2) every fibre is nonempty. That is needed: for the
  empty scheme over `Spec K` every hypothesis of (1) holds, but `𝒪_T → (f_T)_* 𝒪_{X_T}` is not an
  isomorphism for `T = Spec K`.
* The base change square: `X_T = pullback f g` with projections `pullback.fst f g : X_T ⟶ X`
  (written `g'` below) and `pullback.snd f g : X_T ⟶ T` (this is `f_T`), and
  `pullback.condition : g' ≫ f = f_T ≫ g`.
* Sheaves of modules are Mathlib's `Scheme.Modules` with `Scheme.Modules.pullback` (left adjoint
  of `Scheme.Modules.pushforward`). `structureModule X` is `𝒪_X` as an `𝒪_X`-module.
* `baseChangeMap f g F : g^* f_* F ⟶ (f_T)_* g'^* F` is the standard base change map: under the
  adjunction `g^* ⊣ g_*` it corresponds to `f_*` of the unit `F ⟶ g'_* g'^* F`, followed by the
  identification `f_* g'_* = (g' ≫ f)_* = (f_T ≫ g)_* = g_* (f_T)_*`. This is the same
  construction as the comparison map in the merged statement mo-165079.
* `pullbackStructureModuleMap h : h^* 𝒪_X ⟶ 𝒪_Y` (for `h : Y ⟶ X`) corresponds under the
  adjunction `h^* ⊣ h_*` to the ring map `h^# : 𝒪_X ⟶ h_* 𝒪_Y`; it is an isomorphism (this was
  checked in Lean while preparing the statement). `baseChangeStructureModule f g :
  g^* f_* 𝒪_X ⟶ (f_T)_* 𝒪_{X_T}` composes `baseChangeMap f g 𝒪_X` with `(f_T)_*` of this map,
  so its target is literally `(f_T)_* 𝒪_{X_T}`.
* `CohomologicallyFlatInDegreeZero f`: for every scheme `T` and every `g : T ⟶ S`,
  `baseChangeStructureModule f g` is an isomorphism of `𝒪_T`-modules. This is the question's
  definition: formation of `f_* 𝒪_X` commutes with base change along every `T → S`.
* Part (2): the canonical map `𝒪_T → (f_T)_* 𝒪_{X_T}` has, on an open `V ⊆ T`, the component
  `(pullback.snd f g).app V : Γ(T, V) ⟶ Γ(X_T, f_T⁻¹ V)`. A morphism of sheaves is an isomorphism
  if and only if all its components are bijective, so (2) is stated as bijectivity for every `V`.
  (This was checked in Lean to be equivalent to `IsIso` of the corresponding morphism of
  `𝒪_T`-modules `SheafOfModules.unitToPushforwardObjUnit (pullback.snd f g).toRingCatSheafHom`.)
* The hypothesis that the geometric fibres are reduced is repeated in (2), as in the question
  (it also follows from integrality).
-/

namespace OMA.S_mo_61289

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- The structure sheaf `𝒪_X` of a scheme `X`, as a sheaf of `𝒪_X`-modules. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The base change map `g^* f_* F ⟶ (f_T)_* g'^* F` for the cartesian square with
`X_T = pullback f g`, `g' = pullback.fst f g : X_T ⟶ X` and `f_T = pullback.snd f g : X_T ⟶ T`.
It is the adjoint, under `g^* ⊣ g_*`, of the composite
`f_* F ⟶ f_* g'_* g'^* F = (g' ≫ f)_* g'^* F = (f_T ≫ g)_* g'^* F = g_* (f_T)_* g'^* F`,
whose first arrow is `f_*` of the unit of the adjunction `g'^* ⊣ g'_*`. -/
noncomputable def baseChangeMap {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (F : X.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj F) ⟶
      (Scheme.Modules.pushforward (pullback.snd f g)).obj
        ((Scheme.Modules.pullback (pullback.fst f g)).obj F) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    ((Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst f g)).unit.app F) ≫
      (Scheme.Modules.pushforwardComp (pullback.fst f g) f).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr pullback.condition).hom.app _ ≫
      (Scheme.Modules.pushforwardComp (pullback.snd f g) g).inv.app _)

/-- The canonical map `h^* 𝒪_X ⟶ 𝒪_Y` for a morphism of schemes `h : Y ⟶ X`: the adjoint, under
`h^* ⊣ h_*`, of the map `𝒪_X ⟶ h_* 𝒪_Y` given by the ring maps `h.app`. -/
noncomputable def pullbackStructureModuleMap {X Y : Scheme.{u}} (h : Y ⟶ X) :
    (Scheme.Modules.pullback h).obj (structureModule X) ⟶ structureModule Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom)

/-- The canonical base change map `g^* f_* 𝒪_X ⟶ (f_T)_* 𝒪_{X_T}`, where
`X_T = pullback f g` and `f_T = pullback.snd f g`: the base change map for `F = 𝒪_X`, followed by
`(f_T)_*` of the identification `g'^* 𝒪_X ⟶ 𝒪_{X_T}`. -/
noncomputable def baseChangeStructureModule {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj (structureModule X)) ⟶
      (Scheme.Modules.pushforward (pullback.snd f g)).obj (structureModule (pullback f g)) :=
  baseChangeMap f g (structureModule X) ≫
    (Scheme.Modules.pushforward (pullback.snd f g)).map
      (pullbackStructureModuleMap (pullback.fst f g))

/-- `f` is cohomologically flat in degree 0: formation of `f_* 𝒪_X` commutes with base change
along every morphism `g : T ⟶ S`, i.e. the canonical map `g^* f_* 𝒪_X ⟶ (f_T)_* 𝒪_{X_T}` is an
isomorphism for every scheme `T` and every `g`. -/
def CohomologicallyFlatInDegreeZero {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ (T : Scheme.{u}) (g : T ⟶ S), IsIso (baseChangeStructureModule f g)

/-- MathOverflow 61289. Let `f : X ⟶ S` be a proper flat morphism (hence of finite type) of
noetherian schemes.
(1) If every geometric fibre of `f` is reduced, then `f` is cohomologically flat in degree 0.
(2) If moreover every geometric fibre of `f` is integral, then for every `g : T ⟶ S` the
canonical map `𝒪_T → (f_T)_* 𝒪_{X_T}` is an isomorphism, i.e. its component
`(pullback.snd f g).app V` is bijective for every open `V` of `T`. -/
theorem main : ∀ (X S : Scheme.{u}) (f : X ⟶ S) [IsNoetherian X] [IsNoetherian S]
    [IsProper f] [Flat f],
    (GeometricallyReduced f → CohomologicallyFlatInDegreeZero f) ∧
    (GeometricallyReduced f → GeometricallyIntegral f →
      ∀ (T : Scheme.{u}) (g : T ⟶ S) (V : T.Opens),
        Function.Bijective ((pullback.snd f g).app V)) := by
  sorry

end OMA.S_mo_61289

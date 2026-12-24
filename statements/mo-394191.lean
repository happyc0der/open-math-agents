import Mathlib

/-!
# Trivialization of fibration by etale base change

Source: https://mathoverflow.net/questions/394191
Asked by: user45397
Credit: @happyc0der

The question. Let f : Y → X be a smooth fibration over ℂ in the sense that X is a smooth,
quasi-projective, connected variety and f is a smooth, projective (surjective) morphism.
Suppose that every fiber of f is isomorphic. Does there exist a finite étale morphism
g : Z → X such that the base change of f by g, h : Y ×_X Z → Z, is a locally trivial fiber
bundle in the Zariski topology? In a comment the asker explains the last phrase: one can
cover Z by Zariski open subsets such that over any such U, h⁻¹(U) is U-isomorphic to U × F,
where F is the fiber of f.

Status and direction. The question has no posted answer. In the comments abx answers no:
take X simply connected and projective with nontrivial Brauer group (for instance a K3
surface); there are fibrations Y → X with all fibers ℙⁿ that are not Zariski-locally trivial,
and since X is simply connected, finite étale coverings do not improve the situation. David
Benjamin Lim expands this: the Brauer–Severi scheme of a nontrivial Azumaya algebra on a K3
surface should be such a Y. Jason Starr remarks that his relative Isom argument produces a
quasi-finite (not finite) étale g after which f becomes a product. Following these comments,
`main` asserts the answer no: it is not the case that every such f admits such a g. A proof
of `main` is a counterexample; a disproof of `main` would show that such a g always exists.

Modelling choices.
* All schemes are in `Scheme.{0}`. Being over ℂ is an explicit structure map
  `sX : X ⟶ Spec ℂ`; Y and Z are over ℂ through f and g.
* Projective n-space over a scheme S is the fibre product of S and Proj ℤ[x₀, …, xₙ] over
  Spec ℤ (the terminal scheme), as in the formal-conjectures file ProjectiveSpace.lean;
  Mathlib has no projective space of its own.
* Projective morphism, as in Hartshorne: f is a closed immersion into some ℙⁿ_X followed by
  the projection. Over a quasi-projective base over a field this agrees with the EGA notion.
* Variety over ℂ: `sX` separated, locally of finite type and quasi-compact. Quasi-projective:
  an immersion (a locally closed embedding, Mathlib `IsImmersion`) into some ℙᴺ over ℂ,
  commuting with the maps to Spec ℂ; this already implies the variety conditions, which are
  listed for readability. Smooth: Mathlib `Smooth` for `sX` and for f. Connected:
  `ConnectedSpace X`; for a smooth variety this is the same as integral.
* Every fiber of f is isomorphic: for any two closed points x, x' of X, the scheme-theoretic
  fibers of f at x and x', as schemes over ℂ through Y → X → Spec ℂ, are isomorphic over ℂ.
  Only closed points are used: they are the points of the classical variety, and a
  (nonempty) fiber over a non-closed point is not of finite type over ℂ, so it is never
  isomorphic over ℂ to a closed fiber.
* Zariski-locally trivial: there is a scheme F over ℂ such that every point of Z has an open
  neighbourhood U for which h⁻¹(U), written as the fibre product with the inclusion of U,
  is isomorphic over U to U ×_ℂ F. One F serves for all U. F is existentially quantified
  instead of being named as the fiber of f: restricting such an isomorphism to a closed point
  of U (Z is of finite type over ℂ) shows that F is then isomorphic over ℂ to a closed fiber
  of f, so the two readings agree.
* The finite étale g is required to be surjective. Without this the empty Z would make the
  answer trivially yes. As X is connected and a finite étale morphism is open and closed,
  for such g being surjective is the same as Z being nonempty.
* No conditions are put on Y beyond those on f, as in the question.
-/

namespace OMA.S_mo_394191

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The standard grading of the polynomial ring ℤ[x₀, …, xₙ] by total degree. -/
noncomputable local instance gradedFin (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ) :=
  MvPolynomial.gradedAlgebra

/-- The base scheme Spec ℂ. -/
noncomputable abbrev SpecC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- Projective n-space over a scheme S: the fibre product of S and Proj ℤ[x₀, …, xₙ]
over the terminal scheme Spec ℤ. -/
noncomputable abbrev projSpace (n : ℕ) (S : Scheme.{0}) : Scheme.{0} :=
  pullback (terminal.from S)
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ)))

/-- The projection from projective n-space over S to S. -/
noncomputable abbrev projSpaceTo (n : ℕ) (S : Scheme.{0}) : projSpace n S ⟶ S :=
  pullback.fst _ _

/-- A morphism f : Y ⟶ X is projective: it factors as a closed immersion into some
projective space over X followed by the projection. -/
def IsProjectiveHom {X Y : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  ∃ (n : ℕ) (i : Y ⟶ projSpace n X), IsClosedImmersion i ∧ i ≫ projSpaceTo n X = f

/-- A scheme X over ℂ is quasi-projective: it has an immersion into some projective space
over ℂ, compatible with the structure maps. -/
def IsQuasiProjective {X : Scheme.{0}} (sX : X ⟶ SpecC) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ projSpace N SpecC), IsImmersion i ∧ i ≫ projSpaceTo N SpecC = sX

/-- A scheme over ℂ is a variety: separated and of finite type over ℂ. -/
def IsVariety {X : Scheme.{0}} (sX : X ⟶ SpecC) : Prop :=
  IsSeparated sX ∧ LocallyOfFiniteType sX ∧ QuasiCompact sX

/-- All closed fibers of f are isomorphic as schemes over ℂ: for closed points x, x' of X,
the scheme-theoretic fibers of f at x and at x', with their maps to Spec ℂ through
Y ⟶ X ⟶ Spec ℂ, are isomorphic over Spec ℂ. -/
def ClosedFibersIsomorphic {X Y : Scheme.{0}} (sX : X ⟶ SpecC) (f : Y ⟶ X) : Prop :=
  ∀ x ∈ closedPoints X, ∀ x' ∈ closedPoints X,
    Nonempty (Over.mk (f.fiberι x ≫ f ≫ sX) ≅ Over.mk (f.fiberι x' ≫ f ≫ sX))

/-- A morphism h : W ⟶ Z, with Z over ℂ through sZ, is a Zariski-locally trivial fiber
bundle: for some scheme F over ℂ, every point of Z has an open neighbourhood U such that the
part of W over U (the fibre product of h and the inclusion of U) is isomorphic over U to
U ×_ℂ F. -/
def IsZariskiLocallyTrivial {Z W : Scheme.{0}} (sZ : Z ⟶ SpecC) (h : W ⟶ Z) : Prop :=
  ∃ (F : Scheme.{0}) (sF : F ⟶ SpecC), ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
    ∃ e : pullback h U.ι ≅ pullback (U.ι ≫ sZ) sF,
      e.hom ≫ pullback.fst (U.ι ≫ sZ) sF = pullback.snd h U.ι

/-- The answer is no: not every smooth projective surjective f : Y ⟶ X with all closed
fibers isomorphic, over a smooth quasi-projective connected complex variety X, becomes
Zariski-locally trivial after base change along some surjective finite étale g : Z ⟶ X. -/
theorem main : ¬ ∀ (X Y : Scheme.{0}) (sX : X ⟶ SpecC) (f : Y ⟶ X),
    IsVariety sX → Smooth sX → IsQuasiProjective sX → ConnectedSpace X →
    Smooth f → IsProjectiveHom f → Surjective f → ClosedFibersIsomorphic sX f →
    ∃ (Z : Scheme.{0}) (g : Z ⟶ X), IsFinite g ∧ Etale g ∧ Surjective g ∧
      IsZariskiLocallyTrivial (g ≫ sX) (pullback.snd f g) := by
  sorry

end OMA.S_mo_394191

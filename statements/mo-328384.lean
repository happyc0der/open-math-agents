import Mathlib

/-!
# How do I make the components of a Cartier divisor again Cartier divisors?

Katharina Hübner, https://mathoverflow.net/questions/328384

The question, quoted from the source:

  Let D be an effective Cartier divisor on a normal noetherian scheme X. Its irreducible
  components are codimension 1 subschemes, i.e. Weil divisors, of X but not necessarily
  Cartier divisors. I would like to construct a birational morphism f : X' → X such that
  the irreducible components of the pullback f^*D are Cartier divisors. If f were only an
  alteration, that would also be fine.
  If we assume resolution of singularities, this is possible: Just choose f such that X' is
  regular. Then every Weil divisor is Cartier and we are done.
  Is there an argument avoiding resolution of singularities (and the theory of alterations)?

There are no answers. In the comments one user suggests blowing up the components, and the
asker replies: The problem is that I don't know why the exceptional divisor should be
irreducible when blowing up one component.

`main` asserts the positive answer: for every such X and D there is a morphism f of either
kind for which every irreducible component of f^*D is an effective Cartier divisor. This is
the answer the asker is after, and resolution of singularities would give it. A disproof of
`main` is a pair (X, D) for which neither a proper birational morphism nor an alteration
has this property, so it answers no. The wish to avoid resolution of singularities and
alterations concerns the method of proof and cannot be stated formally. `main` is stated
for all normal noetherian schemes (through the reduction to integral ones below), as in the
question, and not only for schemes for which a resolution is known.

Modelling choices.
* Noetherian is Mathlib's `IsNoetherian` (quasi-compact and locally noetherian). X and X'
  are schemes in the same universe.
* Normal means that every local ring is an integrally closed domain (`IsNormalScheme`).
* X is taken integral. By Stacks, Lemma 28.7.7 (Tag 033N), a locally noetherian normal
  scheme is a disjoint union of integral normal schemes, finitely many when X is
  quasi-compact. Solutions over the pieces give a solution over X (take the disjoint union
  of the sources), and de Jong's alterations are defined only over integral schemes, so the
  integral case carries the whole question.
* An effective Cartier divisor is an ideal sheaf (`Scheme.IdealSheafData`, the quasi-coherent
  ideal sheaves) generated near every point, on an affine open, by one non-zero-divisor
  (`IsEffectiveCartier`; Stacks, Lemma 31.14.2, Tag 01WS). Asking this also at points
  outside the support costs nothing: there one takes g = 1 on an affine open missing the
  support.
* The pullback f^*D is `D.comap f`, the scheme-theoretic inverse image, whose support is the
  preimage of the support of D (`Scheme.IdealSheafData.support_comap`). When f^*D is defined
  as a Cartier divisor (for instance for X' integral and f dominant) it is this ideal sheaf.
  Only the support enters the condition.
* The irreducible components of f^*D are the maximal irreducible subsets of its support
  (`irreducibleComponentsOf`; for the whole space this is Mathlib's `irreducibleComponents`).
  Each one carries its reduced induced subscheme structure, given by the vanishing ideal
  sheaf (`Scheme.IdealSheafData.vanishingIdeal`). These are the prime Weil divisors that the
  question calls the components. A component of a closed set is closed, so the closure taken
  in `ComponentsAreCartier` changes nothing.
* A birational morphism is an isomorphism over a dense open subset of X whose preimage is
  dense in X' (`IsBirationalHom`). For proper f with X reduced and noetherian this agrees
  with Stacks, Definition 29.51.1 (Tag 01RO), by Lemma 29.51.5 (Tag 0BAC) and separatedness.
* Properness is added to the birational alternative. The question does not say it, but
  without it the open immersion of the complement of the support of D (a dense open, as D
  is an effective Cartier divisor on an integral scheme) is birational and the pullback of D
  to it is empty, so the question would be trivial. The two routes the asker mentions, a
  resolution of singularities and an alteration, are proper morphisms.
* An alteration is de Jong's notion (Smoothness, semi-stability and alterations, Publ. Math.
  IHES 83, 1996, 2.20): X' integral, f proper and dominant, and f finite over some nonempty
  open subset of X (`IsAlteration`). A proper birational morphism with integral source is an
  alteration.
* The conclusion is the disjunction of the two alternatives, following the sentence about
  alterations: a proof may produce either kind of f, a disproof must exclude both.
* X' is not required to be normal or regular: the question asks only that the components of
  f^*D be Cartier divisors on X'.
-/

namespace OMA.S_mo_328384

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- A scheme is normal if every local ring is an integrally closed domain. -/
def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- The ideal sheaf `I` cuts out an effective Cartier divisor: every point has an affine open
neighbourhood on which `I` is generated by a single non-zero-divisor. -/
def IsEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
    ∃ g : Γ(X, U), g ∈ nonZeroDivisors Γ(X, U) ∧ I.ideal U = Ideal.span {g}

/-- The irreducible components of a subset: its maximal irreducible subsets. -/
def irreducibleComponentsOf {T : Type*} [TopologicalSpace T] (s : Set T) : Set (Set T) :=
  {Z | Z ⊆ s ∧ IsIrreducible Z ∧ ∀ W, W ⊆ s → IsIrreducible W → Z ⊆ W → W = Z}

/-- Every irreducible component of the support of `I`, with its reduced induced subscheme
structure, is an effective Cartier divisor. -/
def ComponentsAreCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ Z ∈ irreducibleComponentsOf (I.support : Set X),
    IsEffectiveCartier (Scheme.IdealSheafData.vanishingIdeal ⟨closure Z, isClosed_closure⟩)

/-- `f` is birational: an isomorphism over a dense open subset of the target whose preimage
is dense in the source. -/
def IsBirationalHom {X' X : Scheme.{u}} (f : X' ⟶ X) : Prop :=
  ∃ U : X.Opens, Dense (U : Set X) ∧ Dense ((f ⁻¹ᵁ U : X'.Opens) : Set X') ∧ IsIso (f ∣_ U)

/-- `f` is an alteration in the sense of de Jong: the source is integral, `f` is proper and
dominant, and `f` is finite over some nonempty open subset of the target. -/
def IsAlteration {X' X : Scheme.{u}} (f : X' ⟶ X) : Prop :=
  IsIntegral X' ∧ IsProper f ∧ IsDominant f ∧
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsFinite (f ∣_ U)

/-- For every effective Cartier divisor D on a normal noetherian integral scheme X there is
a proper birational morphism or an alteration f : X' → X such that every irreducible
component of f^*D, with its reduced structure, is an effective Cartier divisor on X'. -/
theorem main :
    ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], IsNormalScheme X →
      ∀ D : X.IdealSheafData, IsEffectiveCartier D →
        ∃ (X' : Scheme.{u}) (f : X' ⟶ X),
          ((IsProper f ∧ IsBirationalHom f) ∨ IsAlteration f) ∧
            ComponentsAreCartier (D.comap f) := by
  sorry

end OMA.S_mo_328384

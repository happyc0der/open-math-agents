import Mathlib

/-!
# Deformations of vector bundles and tubular neighborhood

Source: https://mathoverflow.net/questions/369540
Asked by: user127776 (posted 19 Aug 2020; the question formalized here was added as Q1 in the
edit of 2 Oct 2020)
Credit: @happyc0der

The question (Q1 of the source, which the asker calls the main question). Throughout the post,
X is a smooth variety, Z a closed smooth subvariety and U its complement. In Q1: assume
X = Y × 𝔸¹ where Y is a smooth projective variety over a field, and Z = Y × {0}. Given two vector
bundles on X where they are isomorphic on U and Z, is it possible to deform one of them to the
other, where throughout the deformation the restriction to U and Z remain the same vector
bundles? (In other words find a vector bundle on X × 𝔸¹ where its restrictions at times 0 and 1
give the original two vector bundles and the restriction to U × 𝔸¹ and Z × 𝔸¹ are just extended
vector bundles from U and Z respectively.) The asker notes that here the obstructions in K₀ or in
Chern classes vanish automatically.

Direction and status. `main` asserts the positive answer: for every field k, every smooth
projective variety Y over k and all vector bundles V₁, V₂ on X that are isomorphic on U and on Z,
such a deformation exists. This is the answer the asker hopes for (in Q3 they expect such
deformations to follow from an affineness of the set of extensions). A proof of `main` answers
yes; a disproof of `main`, that is a counterexample, answers no; the site counts either as a
solution. On 25 Dec 2026 the question had no answers and no comments.

Not formalized. Q2 (a nice obstruction theory for extending a bundle on Z to the formal
completion of X along Z, and a nice description of all extensions) is open-ended; Q3 (deforming
two such extensions into each other) needs formal completions, which Mathlib lacks; Q4 (the
general form of Q1 for any smooth pair Z ⊆ X, assuming equal classes in K₀(X)) is a
generalisation. The site's solution criterion concerns Q1 only.

Modelling choices.
* All schemes are in `Scheme.{0}` and the field is `k : Type`. Being over k is an explicit
  structure morphism to Spec k. The affine line is Spec k[t]; its k-point t = c is Spec of
  evaluation at c.
* Smooth projective variety over k: an integral scheme Y whose structure morphism sY is
  separated, locally of finite type, quasi-compact and smooth (Mathlib `Smooth`), and factors as a
  closed immersion into projective n-space over k followed by the projection. Projective n-space
  over k is the fibre product of Spec k and Proj ℤ[x₀, …, xₙ] over Spec ℤ, as in earlier merged
  statements; Mathlib has no projective space of its own. Integral, not geometrically integral
  (the convention of the Stacks project, Tag 020D). This does not change the question: a smooth
  projective k-scheme is a
  finite disjoint union of integral ones and all the data split along it, and an integral one is a
  geometrically integral smooth projective variety over the finite separable extension
  H⁰(Y, 𝒪_Y) of k, with the same X, Z and U.
* X = Y ×_k 𝔸¹ is the fibre product of sY and the structure morphism of the line (coordinate t),
  with structure morphism sX through the line. X × 𝔸¹ is the same construction applied to sX
  (time coordinate s).
* Z = Y × {0} is the image of the zero section i₀ : Y ⟶ X, the morphism whose first component is
  the identity of Y and whose second component is the point t = 0 (`IsSlice sY 0 i₀`). It
  identifies Y with Z, so restricting a sheaf to Z is pulling it back along i₀. U = X ∖ Z is the
  open subscheme whose underlying set is the complement of the image of i₀. `main` quantifies over
  all such i₀ and U. Both exist and are unique (i₀ by the universal property of the fibre product;
  it is a closed immersion, so its image is closed), so these quantifiers are neither vacuous nor
  restrictive.
* Vector bundle: a locally free sheaf of finite rank, that is an object of Mathlib's `X.Modules`
  such that every point has an open neighbourhood on which it is isomorphic to a free module of
  finite rank (as in the merged statement mo-120776). Isomorphic means isomorphic as sheaves of
  modules.
* Restriction to U is Mathlib's `restrict` along the open immersion of U (isomorphic to the
  pullback, `Scheme.Modules.restrictFunctorIsoPullback`). Restriction to Z and to the time slices
  is Mathlib's `Scheme.Modules.pullback`, the left adjoint of the pushforward, that is the usual
  inverse image of sheaves of modules.
* Deformation: a vector bundle W on X × 𝔸¹ whose pullbacks along the slices s = 0 and s = 1 (the
  morphisms e : X ⟶ X × 𝔸¹ with `IsSlice sX 0 e`, resp. `IsSlice sX 1 e`; each exists and is
  unique) are isomorphic to V₁ and to V₂, and whose restrictions to U × 𝔸¹ and to Z × 𝔸¹ are
  extended from U and from Z (`IsExtendedFrom`): for S = U or S = Z, the pullback of W to
  S ×_X (X × 𝔸¹), which is S × 𝔸¹, is isomorphic to the pullback, along the projection to S, of
  some sheaf of modules G on S. Restricting to time 0 shows that such a G is isomorphic to the
  restriction of V₁ to S, so leaving G unnamed loses nothing. The phrase that the restrictions
  remain the same throughout the deformation is formalized through the asker's own reformulation
  in parentheses.
-/

namespace OMA.S_mo_369540

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The standard grading of the polynomial ring ℤ[x₀, …, xₙ] by total degree. -/
noncomputable local instance gradedFin (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ) :=
  MvPolynomial.gradedAlgebra

/-- The base scheme Spec k. -/
noncomputable abbrev SpecK (k : Type) [Field k] : Scheme.{0} := Spec (CommRingCat.of k)

/-- The affine line over k, Spec k[t]. -/
noncomputable abbrev Line (k : Type) [Field k] : Scheme.{0} :=
  Spec (CommRingCat.of (Polynomial k))

/-- The structure morphism of the affine line over k. -/
noncomputable abbrev lineTo (k : Type) [Field k] : Line k ⟶ SpecK k :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))

/-- The k-rational point t = c of the affine line: Spec of evaluation at c. -/
noncomputable abbrev linePt {k : Type} [Field k] (c : k) : SpecK k ⟶ Line k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))

/-- Projective n-space over a scheme S: the fibre product of S and Proj ℤ[x₀, …, xₙ] over the
terminal scheme Spec ℤ. -/
noncomputable abbrev projSpace (n : ℕ) (S : Scheme.{0}) : Scheme.{0} :=
  pullback (terminal.from S)
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ)))

/-- The projection from projective n-space over S to S. -/
noncomputable abbrev projSpaceTo (n : ℕ) (S : Scheme.{0}) : projSpace n S ⟶ S :=
  pullback.fst _ _

/-- Y, with structure morphism sY, is a smooth projective variety over k: Y is integral, sY is
separated, of finite type and smooth, and sY factors as a closed immersion into some projective
space over k followed by the projection. -/
def IsSmoothProjectiveVariety {k : Type} [Field k] {Y : Scheme.{0}} (sY : Y ⟶ SpecK k) : Prop :=
  AlgebraicGeometry.IsIntegral Y ∧ IsSeparated sY ∧ LocallyOfFiniteType sY ∧ QuasiCompact sY ∧
    AlgebraicGeometry.Smooth sY ∧
    ∃ (n : ℕ) (i : Y ⟶ projSpace n (SpecK k)), IsClosedImmersion i ∧
      i ≫ projSpaceTo n (SpecK k) = sY

/-- T ×_k 𝔸¹, for a scheme T with structure morphism sT to Spec k. -/
noncomputable abbrev timesLine {k : Type} [Field k] {T : Scheme.{0}} (sT : T ⟶ SpecK k) :
    Scheme.{0} :=
  pullback sT (lineTo k)

/-- The structure morphism of T ×_k 𝔸¹ to Spec k (through the line). -/
noncomputable abbrev timesLineTo {k : Type} [Field k] {T : Scheme.{0}} (sT : T ⟶ SpecK k) :
    timesLine sT ⟶ SpecK k :=
  pullback.snd sT (lineTo k) ≫ lineTo k

/-- e : T ⟶ T ×_k 𝔸¹ is the slice at the point c of the line: its first component is the identity
of T and its second component is the constant morphism to the point c. Such an e exists and is
unique. -/
def IsSlice {k : Type} [Field k] {T : Scheme.{0}} (sT : T ⟶ SpecK k) (c : k)
    (e : T ⟶ timesLine sT) : Prop :=
  e ≫ pullback.fst sT (lineTo k) = 𝟙 T ∧ e ≫ pullback.snd sT (lineTo k) = sT ≫ linePt c

/-- The free sheaf of modules of rank n on X. -/
noncomputable def freeModule (X : Scheme.{0}) (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (Fin n)

/-- A sheaf of modules is a vector bundle if it is locally free of finite rank: every point has an
open neighbourhood on which it is isomorphic to a free module of finite rank. -/
def IsVectorBundle {X : Scheme.{0}} (E : X.Modules) : Prop :=
  ∀ p : X, ∃ (U : X.Opens) (n : ℕ),
    p ∈ U ∧ Nonempty (E.restrict U.ι ≅ freeModule U.toScheme n)

/-- For q : XA ⟶ X (in `main`, the projection X × 𝔸¹ ⟶ X) and j : S ⟶ X, the restriction of W to
S ×_X XA (in `main`, S × 𝔸¹) is extended from S: it is isomorphic to the pullback, along the
projection S ×_X XA ⟶ S, of some sheaf of modules G on S. -/
def IsExtendedFrom {X XA S : Scheme.{0}} (q : XA ⟶ X) (j : S ⟶ X) (W : XA.Modules) : Prop :=
  ∃ G : S.Modules, Nonempty ((Scheme.Modules.pullback (pullback.snd j q)).obj W ≅
    (Scheme.Modules.pullback (pullback.fst j q)).obj G)

/-- Q1 has a positive answer. For every field k and every smooth projective variety Y over k
(structure morphism sY), let X = Y ×_k 𝔸¹ (`timesLine sY`), let i₀ be the zero section, so that
Z = Y × {0} is its image, and let U = X ∖ Z. Then for all vector bundles V₁, V₂ on X that are
isomorphic on U and on Z there is a vector bundle W on X × 𝔸¹ (`timesLine (timesLineTo sY)`)
whose restrictions to the times s = 0 and s = 1 are isomorphic to V₁ and V₂ and whose
restrictions to U × 𝔸¹ and Z × 𝔸¹ are extended from U and from Z. -/
theorem main :
    ∀ (k : Type) [Field k] (Y : Scheme.{0}) (sY : Y ⟶ SpecK k),
      IsSmoothProjectiveVariety sY →
      ∀ (i₀ : Y ⟶ timesLine sY), IsSlice sY 0 i₀ →
      ∀ (U : (timesLine sY).Opens), (U : Set (timesLine sY)) = (Set.range i₀.base)ᶜ →
      ∀ (V₁ V₂ : (timesLine sY).Modules), IsVectorBundle V₁ → IsVectorBundle V₂ →
        Nonempty (V₁.restrict U.ι ≅ V₂.restrict U.ι) →
        Nonempty ((Scheme.Modules.pullback i₀).obj V₁ ≅ (Scheme.Modules.pullback i₀).obj V₂) →
        ∃ W : (timesLine (timesLineTo sY)).Modules, IsVectorBundle W ∧
          (∀ e, IsSlice (timesLineTo sY) 0 e →
            Nonempty ((Scheme.Modules.pullback e).obj W ≅ V₁)) ∧
          (∀ e, IsSlice (timesLineTo sY) 1 e →
            Nonempty ((Scheme.Modules.pullback e).obj W ≅ V₂)) ∧
          IsExtendedFrom (pullback.fst (timesLineTo sY) (lineTo k)) U.ι W ∧
          IsExtendedFrom (pullback.fst (timesLineTo sY) (lineTo k)) i₀ W := by
  sorry

end OMA.S_mo_369540

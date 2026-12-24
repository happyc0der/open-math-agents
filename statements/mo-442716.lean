import Mathlib

/-!
# Étale fundamental groups of X_K for different algebraically closed fields K

Source: https://mathoverflow.net/questions/442716
(Calculating étale fundamental groups from the usual fundamental group; asked by FPV;
no answers, two comments.)

The question, closely paraphrased. Let X be a connected affine smooth variety over ℚ, with a
point x ∈ X(Spec ℚ). For any algebraically closed field K of characteristic zero, consider the
base change X_K = X ×_{Spec ℚ} Spec K and the geometric point x̄_K ∈ X_K(Spec K) lying over x.
Then π₁(X_K, x̄_K) is the profinite group associated to the Galois category of finite étale
schemes over X_K; for K = ℂ it is the profinite completion of the topological fundamental group
of the analytification of X_ℂ. The asker asks whether there is a relation between the étale
fundamental groups π₁(X_K, x̄_K), for an arbitrary algebraically closed field K of
characteristic zero, and the group π₁(X_ℂ, x̄_ℂ), and remarks that the two seem to agree for
𝔾_m, 𝔸ⁿ and ℙⁿ.

What `main` asserts. We read the relation asked for as the agreement the asker observed in
examples: π₁(X_K, x̄_K) and π₁(X_ℂ, x̄_ℂ) are isomorphic as profinite groups, that is, as
topological groups. The theorem `main` asserts the answer yes: for every X, x and K as above
there is a group isomorphism between the two groups which is also a homeomorphism. No field
embedding between K and ℂ is given in the question, so the comparison is an abstract
isomorphism, not a map induced by an embedding. A disproof of `main` exhibits X, x and K for
which the two profinite groups are not isomorphic, which answers no.

Modelling choices.
* Schemes live in `Scheme.{0}`, so ℚ, ℂ and K are types in `Type`.
* X comes with its structure morphism f : X ⟶ Spec ℚ. Connected affine smooth variety over ℚ
  is `IsAffine X`, `ConnectedSpace X` and `Smooth f`. Smooth includes locally of finite
  presentation, so with affineness X is separated and of finite type over ℚ. A connected
  scheme smooth over a field is normal and noetherian, hence integral; having a rational point
  it is geometrically connected (Stacks 04KV), hence geometrically integral. So every usual
  convention for the word variety is met and no further hypothesis is added.
* The rational point x is a section of f, that is x ≫ f = 𝟙.
* X_K is the pullback of f along Spec K ⟶ Spec ℚ (the morphism induced by `algebraMap ℚ K`),
  and x̄_K is the K-point of X_K obtained by `pullback.lift` from Spec K ⟶ Spec ℚ ⟶ X and the
  identity of Spec K: the unique section of X_K ⟶ Spec K lying over x.
* Finite étale schemes over S form the full subcategory of `Over S` on the objects whose
  structure morphism is `IsFinite` and `Etale` (the same definition as in the merged statement
  mo-77800).
* The fibre functor at a geometric point x̄ : Spec K ⟶ S sends a finite étale Y ⟶ S to the set
  of S-morphisms Spec K ⟶ Y, the lifts of x̄ to Y. As K is algebraically closed this set is the
  set of points of the geometric fibre of Y over x̄.
* π₁(S, x̄) is the automorphism group of the fibre functor, with the topology induced by its
  embedding into the product, over all finite étale Y, of the permutation groups of the fibres,
  each with the discrete topology. This is the topology of Stacks 0BMQ, which puts the
  compact-open topology on each factor; that topology is discrete here because the fibres of a
  finite étale morphism over a geometric point are finite. It is also the topology Mathlib puts
  on `Aut F` in `CategoryTheory.PreGaloisCategory`; that instance is not reused because it needs
  F valued in `FintypeCat`, which would require proving finiteness of the fibres inside a
  definition.
* An isomorphism of profinite groups is a `ContinuousMulEquiv` (≃ₜ*).

Context, not part of the statement. In the comments, Will Sawin writes that π₁(X_K, x̄_K) is
independent of the choice of the algebraically closed field K of characteristic zero (Lefschetz
principle, contained in SGA 1), and R. van Dobben de Bruyn points to SGA 1, Exp. X, Cor. 1.8,
which states the invariance of π₁ under an extension of algebraically closed base fields for a
proper connected scheme (see also Stacks 0A49). So `main` is expected to hold.
-/

namespace OMA.S_mo_442716

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

/-- An object of the slice over S is finite étale when its structure morphism is finite and
étale. -/
def finiteEtale (S : Scheme.{0}) : ObjectProperty (Over S) :=
  fun T => IsFinite T.hom ∧ Etale T.hom

/-- The category of finite étale S-schemes, a full subcategory of the slice over S. -/
abbrev FEt (S : Scheme.{0}) := (finiteEtale S).FullSubcategory

/-- The fibre functor at a point xbar : T ⟶ S of S, viewed as an object of the slice over S:
a finite étale Y ⟶ S goes to the set of S-morphisms from T to Y. -/
def fiber {S : Scheme.{0}} (xbar : Over S) : FEt S ⥤ Type :=
  (finiteEtale S).ι ⋙ coyoneda.obj (op xbar)

/-- The étale fundamental group π₁(S, xbar): the automorphism group of the fibre functor. -/
abbrev Pi1 {S : Scheme.{0}} (xbar : Over S) := Aut (fiber xbar)

/-- The profinite topology on π₁(S, xbar): the coarsest topology for which, for every finite
étale Y, the map sending σ to the permutation of the fibre over Y induced by σ is continuous
for the discrete topology on the permutation group. Equivalently, the topology induced by the
embedding into the product of these discrete permutation groups. -/
instance {S : Scheme.{0}} (xbar : Over S) : TopologicalSpace (Pi1 xbar) :=
  ⨅ Y : FEt S, TopologicalSpace.induced
    (fun σ : Pi1 xbar => ((σ.app Y).toEquiv : Equiv.Perm ((fiber xbar).obj Y))) ⊥

/-- The morphism Spec K ⟶ Spec ℚ for a field K of characteristic zero. -/
noncomputable def toSpecQ (K : Type) [Field K] [CharZero K] : Spec (.of K) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ K))

/-- The base change X_K = X ×_{Spec ℚ} Spec K. -/
noncomputable abbrev baseChange {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))
    (K : Type) [Field K] [CharZero K] : Scheme.{0} :=
  pullback f (toSpecQ K)

/-- The geometric point x̄_K : Spec K ⟶ X_K lying over the rational point x: its components
are Spec K ⟶ Spec ℚ ⟶ X and the identity of Spec K. -/
noncomputable def geomPoint {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))
    (x : Spec (.of ℚ) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (K : Type) [Field K] [CharZero K] : Over (baseChange f K) :=
  Over.mk (pullback.lift (toSpecQ K ≫ x) (𝟙 _)
    (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp]))

/-- For a connected affine smooth ℚ-scheme X with a rational point x and any algebraically
closed field K of characteristic zero, π₁(X_K, x̄_K) and π₁(X_ℂ, x̄_ℂ) are isomorphic as
topological groups. -/
theorem main :
    ∀ (X : Scheme.{0}) [IsAffine X] [ConnectedSpace X] (f : X ⟶ Spec (.of ℚ)) [Smooth f]
      (x : Spec (.of ℚ) ⟶ X) (hx : x ≫ f = 𝟙 _)
      (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
      Nonempty (Pi1 (geomPoint f x hx K) ≃ₜ* Pi1 (geomPoint f x hx ℂ)) := by
  sorry

end OMA.S_mo_442716

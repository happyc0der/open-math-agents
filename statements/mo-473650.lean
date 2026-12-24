import Mathlib

/-!
# If the complement of a knot K fibers over the circle, is K necessarily fibered?

Source: https://mathoverflow.net/questions/473650
Credit: @happyc0der

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The source (Patrick Perras, MathOverflow question 473650, 2024)

Let K ⊆ S^3 be a knot in the 3-sphere and assume there exists a smooth map
p : S^3 ∖ K → S^1 which is a fiber bundle.
Question: Does there exist a smooth fiber bundle q : S^3 ∖ K → S^1 such that for every t ∈ S^1
the fiber p^{-1}(t) together with K forms an orientable connected compact 2-dimensional
submanifold F_t of S^3 with ∂F_t = K?

In an edit the asker records from the comments that the fibers are orientable and that a lift
through the covering x ↦ x^n of the circle makes them connected, so that what remains is
∂F_t = K. The comments (HJRW, Bruno Martelli) read the question as asking why fibering of the
complement agrees with the usual definition of a fibered knot (fibers whose closures are Seifert
surfaces with boundary K).

## What `main` states

`main` asserts the positive answer: for every smooth knot K, the image of a smooth embedding
γ of the circle into S^3, whose complement admits a smooth fiber bundle over the circle, there is
a smooth fiber bundle q of the complement over the circle such that for every t the set
q⁻¹(t) ∪ K is the image of a smooth embedding of a compact connected orientable smooth surface
with boundary, which maps the boundary of the surface onto K. A disproof of `main` (a smooth knot
whose complement fibers smoothly over the circle but which admits no such q) answers no.
The only answer (score 2, not accepted) sketches a proof of yes, and the comments supply the
remaining steps (Ian Agol: disconnected fibers; HJRW: Mayer–Vietoris shows that the boundary of
a fiber is the longitude K).

## Modelling choices

* S^3 is the unit sphere of `EuclideanSpace ℝ (Fin 4)` and S^1 is Mathlib's `Circle`, each with
  Mathlib's smooth structure; smooth means C^∞ throughout. S^3 ∖ K carries the smooth structure
  of an open subset of S^3 (`knotComplement`).
* A knot is a smooth knot: K is the image of a smooth embedding γ of the circle into S^3
  (`Manifold.IsSmoothEmbedding`: an immersion that is a topological embedding), as the answer
  assumes. The conclusion asks for a smooth surface with boundary K, which needs K smooth.
* The hypothesis, a smooth map which is a fiber bundle, is read as a smooth fiber bundle: this
  is the notion of the question's own conclusion, of the asker's edit (the lift q is called a
  smooth fiber bundle, and (0,1) × F is said to be diffeomorphic to an open subset of
  S^3 ∖ K) and of the answer. `IsSmoothFiberBundle p` is smooth local triviality: each point of
  the circle has an open neighbourhood U and a diffeomorphism from p⁻¹(U) onto U × F, for some
  smooth surface F without boundary, whose first coordinate is p. Smoothness of p follows, and
  so does surjectivity, as the circle is connected and S^3 ∖ K is nonempty. F may be
  disconnected or noncompact and may depend on U; it has dimension 2, the only dimension for
  which a nonempty 3-manifold can be diffeomorphic to U × F.
* Submanifold is read in the smooth category (the answer smooths its surfaces): F_t is the image
  of a smooth embedding e of an abstract compact connected smooth surface S with boundary
  (modelled on the closed half-plane, `𝓡∂ 2`), and ∂F_t = K says that e maps the manifold
  boundary of S onto K. As q⁻¹(t) does not meet K and e is injective, e then maps the interior of
  S onto q⁻¹(t). An embedding near a boundary point looks, in charts, like the inclusion of a
  half-plane into a plane of ℝ^3, so F_t meets K like a surface with boundary.
* Mathlib has no orientability of manifolds, so `IsOrientable S` asks for an oriented atlas:
  charts of the maximal smooth atlas of S covering S such that every transition map has positive
  Jacobian determinant at every point of its domain (derivatives within the closed half-plane,
  where they are unique). The transition maps are smooth, being changes between charts of the
  maximal atlas, so these derivatives are the true ones.
* The question's last line writes p^{-1}(t) where q^{-1}(t) is meant (q is the bundle asked
  for); `main` uses q.
* Fibers and surfaces are taken in `Type`; they are homeomorphic to subsets of S^3, so nothing
  is lost.
-/

namespace OMA.S_mo_473650

open Manifold TopologicalSpace Set
open scoped Manifold ContDiff

/-- The unit 3-sphere in Euclidean 4-space, with Mathlib's smooth manifold structure. -/
abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The complement of the image of a continuous loop in S3, as an open subset of S3
(the image is compact, hence closed). It inherits the smooth structure of S3. -/
def knotComplement (γ : Circle → S3) (hγ : Continuous γ) : Opens S3 :=
  ⟨(range γ)ᶜ, (isCompact_range hγ).isClosed.isOpen_compl⟩

/-- `p` is a smooth fiber bundle over the circle: every point `t` of the circle has an open
neighbourhood `U` with open preimage, together with a smooth surface `F` (no boundary) and a
diffeomorphism `φ` from `p⁻¹(U)` onto `U × F` whose first coordinate is `p`. -/
def IsSmoothFiberBundle {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : X → Circle) : Prop :=
  ∀ t : Circle, ∃ (U : Opens Circle) (hU : IsOpen (p ⁻¹' U)), t ∈ U ∧
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F)
      (φ : Diffeomorph (𝓡 3) ((𝓡 1).prod (𝓡 2)) (⟨p ⁻¹' U, hU⟩ : Opens X) (U × F) ∞),
      ∀ x, ((φ x).1 : Circle) = p x

/-- A smooth surface with boundary is orientable: some family of charts from its maximal
smooth atlas covers it, and every transition map between two charts of the family has positive
Jacobian determinant at every point of its domain. -/
def IsOrientable (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    Prop :=
  ∃ A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S, (∀ x, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ ((e.extend (𝓡∂ 2)).symm.trans (e'.extend (𝓡∂ 2))).source,
      0 < (fderivWithin ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm)
        (range (𝓡∂ 2)) y).det

/-- `F` is a Seifert surface with boundary `K`: `F` is the image of a smooth embedding `e` into
S3 of a compact, connected, orientable smooth surface `S` with boundary, and `e` maps the
manifold boundary of `S` onto `K`. -/
def IsSeifertSurface (F K : Set S3) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : CompactSpace S) (_ : ConnectedSpace S),
    IsOrientable S ∧ ∃ e : S → S3, IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ e ∧
      range e = F ∧ e '' (𝓡∂ 2).boundary S = K

/-- Positive answer: if the complement of the smooth knot K = range γ admits a smooth fiber
bundle over the circle, then it admits a smooth fiber bundle `q` over the circle such that, for
every `t`, the fiber `q⁻¹(t)` together with K is a compact connected orientable smooth surface
in S3 with boundary exactly K. -/
theorem main :
    ∀ (γ : Circle → S3) (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ),
      (∃ p : knotComplement γ hγ.isEmbedding.continuous → Circle, IsSmoothFiberBundle p) →
      ∃ q : knotComplement γ hγ.isEmbedding.continuous → Circle, IsSmoothFiberBundle q ∧
        ∀ t : Circle, IsSeifertSurface (Subtype.val '' (q ⁻¹' {t}) ∪ range γ) (range γ) := by
  sorry

end OMA.S_mo_473650

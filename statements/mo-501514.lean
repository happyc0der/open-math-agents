import Mathlib

/-!
# Subtle gap between PL and SMOOTH in dimension 4

Source: https://mathoverflow.net/questions/501514 (asked 2025-10-11; no answers; four comments,
the last on 2025-10-13).
Credit: @happyc0der

The question. Every smooth manifold has a compatible PL structure, and in dimension 4 every PL
manifold admits at least one compatible smooth structure. The asker then states:

  Statement A. Any closed, oriented, PL 4-manifold admits a unique compatible smooth structure
  (up to diffeomorphism).

  Question. Is Statement A correct?

The asker distinguishes three equivalence relations on the compatible smooth structures of a
fixed PL manifold (concordance, isotopy, diffeomorphism; Hirsch and Mazur, Smoothings of
piecewise linear manifolds, p. 11), with isotopy implying both concordance and diffeomorphism,
and explicitly asks for uniqueness up to diffeomorphism. They worry that both steps of the usual
argument (step 1, uniqueness up to concordance by obstruction theory; step 2, concordance implies
isotopy) may hold only in dimensions at least 5, as the literature they consulted (Kirby and
Siebenmann, Hirsch and Mazur, Scorpan) often suggests without saying so explicitly, and they
found all five cited sources (these three, Gompf and Stipsicz, Munkres) insufficient.

`main` asserts the affirmative answer: Statement A, existence together with uniqueness up to
diffeomorphism. A disproof of `main` answers the question in the negative.

Status: the question has no answer on MathOverflow, but the comments address the asker's doubt.
Thorgott (2025-10-11) pointed out that Hirsch and Mazur, Part II, Theorem 4.1 (together with a
connectivity estimate for PL/O) gives step 1, and Part I, Theorem 4.1 (concordance implies
isotopy) gives step 2; that neither statement has a dimension restriction; and that Freedman and
Quinn, Topology of 4-manifolds, Theorem 8.3B combines them (its proof refers back to Hirsch and
Mazur). The asker agreed (2025-10-13): Hirsch and Mazur make no mention of dimension
constraints, and Freedman and Quinn say that the dimension restriction is needed only when TOP
is involved. Standard smoothing theory (PL/O is 6-connected, which in degree 4 rests on Cerf's
theorem Gamma_4 = 0) is therefore the expected proof of Statement A, so `main` is expected to be
true. Carlo Beenakker also linked the related question https://mathoverflow.net/questions/320205,
which the asker said is based on the same folklore claim (PL = SMOOTH in dimension 4).

Modelling choices.
* `E4` is `EuclideanSpace ℝ (Fin 4)`, the model space of the PL charts and of the smooth charts
  (`𝓡 4`). Charts have no boundary.
* A PL map on an open set `U` of `E4` is given by its local description: every point of `U` has a
  neighbourhood that is the union of finitely many nondegenerate 4-simplices contained in `U`,
  on each of which the map agrees with an affine map. Simplices are convex hulls of five
  affinely independent points. This local description is equivalent to the usual definition
  (affine on each simplex of some locally finite triangulation of `U`).
  Orientation-preserving means every such affine piece has positive determinant (the affine
  piece on a nondegenerate simplex is unique).
* A closed oriented PL 4-manifold is a compact Hausdorff space `M` with a charted space structure
  modelled on `E4` whose transition maps `e.symm ≫ₕ e'` (for all charts `e`, `e'` of the atlas)
  are orientation-preserving PL on their domains (an oriented PL atlas; the PL structure is the
  maximal atlas it generates).
* A piecewise differentiable map in the sense of Whitehead (`IsPDOn`) has the same local
  description, but on each simplex it agrees with a `C^∞` map, defined on an open set containing
  the simplex, whose derivative is injective at every point of the simplex (a nondegenerate
  piecewise smooth map, as in Whitehead's `C^∞` triangulations and in Munkres, Elementary
  Differential Topology).
* A compatible smooth structure on `M` is encoded as a pair `(N, f)`: a `C^∞` manifold `N`
  modelled on `𝓡 4` and a homeomorphism `f : M ≃ₜ N` such that every coordinate expression
  `ψ ∘ f ∘ φ⁻¹`, from a PL chart `φ` of `M` to a smooth chart `ψ` of `N`, is piecewise
  differentiable on its domain (Whitehead compatibility: the PL structure of `M` is a
  `C^∞` triangulation of the smooth structure). Transporting the smooth structure of `N` along
  `f` gives a smooth structure on `M` compatible with its PL structure, and every compatible
  smooth structure arises this way; pairs avoid putting two charted space structures on one type.
  Compatibility is tested against the given atlases; since piecewise differentiable maps are
  stable under precomposition with PL homeomorphisms and postcomposition with diffeomorphisms,
  this is the same as compatibility of the maximal atlases.
* Uniqueness up to diffeomorphism: for any two compatible smooth structures `(N₁, f₁)` and
  `(N₂, f₂)`, the smooth manifolds `N₁` and `N₂` are diffeomorphic (a `C^∞` diffeomorphism,
  Mathlib's `N₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ N₂`). No relation between the diffeomorphism and `f₁`, `f₂` is
  required, and it need not preserve orientations: this is the diffeomorphism relation of the
  question, weaker than isotopy and concordance.
* Both the existence and the uniqueness part of Statement A are kept, and the hypothesis that
  `M` is oriented is kept. Manifolds and smooth structures live in `Type`; every closed manifold
  embeds in some Euclidean space, so this loses no generality.
-/

namespace OMA.S_mo_501514

open scoped Manifold ContDiff Topology

/-- Euclidean 4-space, the model space of both the PL charts and the smooth charts. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed geometric simplex spanned by five points of `E4` (a nondegenerate 4-simplex when
the points are affinely independent). -/
def simplex (v : Fin 5 → E4) : Set E4 := convexHull ℝ (Set.range v)

/-- `f` is orientation-preserving piecewise linear on `U`: every `x ∈ U` has a neighbourhood which
is the union of finitely many nondegenerate 4-simplices contained in `U`, on each of which `f`
agrees with an affine map of positive determinant. -/
def IsOrientedPLOn (f : E4 → E4) (U : Set E4) : Prop :=
  ∀ x ∈ U, ∃ S : Finset (Fin 5 → E4),
    (⋃ v ∈ S, simplex v) ∈ 𝓝 x ∧
    ∀ v ∈ S, AffineIndependent ℝ v ∧ simplex v ⊆ U ∧
      ∃ A : E4 →ᵃ[ℝ] E4, 0 < LinearMap.det A.linear ∧ Set.EqOn f A (simplex v)

/-- `g` is piecewise differentiable on `U` in the sense of Whitehead: every `x ∈ U` has a
neighbourhood which is the union of finitely many nondegenerate 4-simplices contained in `U`, on
each of which `g` agrees with a `C^∞` map `G`, defined on an open set `W` containing the simplex,
whose derivative is injective at every point of the simplex. -/
def IsPDOn (g : E4 → E4) (U : Set E4) : Prop :=
  ∀ x ∈ U, ∃ S : Finset (Fin 5 → E4),
    (⋃ v ∈ S, simplex v) ∈ 𝓝 x ∧
    ∀ v ∈ S, AffineIndependent ℝ v ∧ simplex v ⊆ U ∧
      ∃ (G : E4 → E4) (W : Set E4), IsOpen W ∧ simplex v ⊆ W ∧ ContDiffOn ℝ ∞ G W ∧
        (∀ y ∈ simplex v, Function.Injective (fderiv ℝ G y)) ∧ Set.EqOn g G (simplex v)

/-- The atlas of `M` is an oriented PL atlas: every transition map between charts of the atlas is
orientation-preserving PL on its (open) domain. -/
def IsOrientedPLAtlas (M : Type) [TopologicalSpace M] [ChartedSpace E4 M] : Prop :=
  ∀ e ∈ atlas E4 M, ∀ e' ∈ atlas E4 M, IsOrientedPLOn (e.symm ≫ₕ e') (e.symm ≫ₕ e').source

/-- The homeomorphism `f : M ≃ₜ N` from a PL manifold `M` to a smooth manifold `N` is a compatible
smoothing (Whitehead): every coordinate expression `ψ ∘ f ∘ φ⁻¹`, from a PL chart `φ` of `M` to a
smooth chart `ψ` of `N`, is piecewise differentiable on its domain. -/
def IsCompatibleSmoothing {M N : Type} [TopologicalSpace M] [ChartedSpace E4 M]
    [TopologicalSpace N] [ChartedSpace E4 N] (f : M ≃ₜ N) : Prop :=
  ∀ φ ∈ atlas E4 M, ∀ ψ ∈ atlas E4 N,
    IsPDOn (φ.symm ≫ₕ f.toOpenPartialHomeomorph ≫ₕ ψ)
      (φ.symm ≫ₕ f.toOpenPartialHomeomorph ≫ₕ ψ).source

/-- Statement A: every closed oriented PL 4-manifold `M` admits a compatible smooth structure, and
any two compatible smooth structures on `M` give diffeomorphic smooth manifolds. -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E4 M],
      IsOrientedPLAtlas M →
      (∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E4 N)
          (_ : IsManifold (𝓡 4) ∞ N) (f : M ≃ₜ N), IsCompatibleSmoothing f) ∧
      (∀ (N₁ : Type) [TopologicalSpace N₁] [ChartedSpace E4 N₁] [IsManifold (𝓡 4) ∞ N₁]
          (N₂ : Type) [TopologicalSpace N₂] [ChartedSpace E4 N₂] [IsManifold (𝓡 4) ∞ N₂]
          (f₁ : M ≃ₜ N₁) (f₂ : M ≃ₜ N₂),
          IsCompatibleSmoothing f₁ → IsCompatibleSmoothing f₂ →
          Nonempty (N₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ N₂)) := by
  sorry

end OMA.S_mo_501514

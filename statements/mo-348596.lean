import Mathlib

/-!
# Do we have D^b_coh(X) ≃ D^b(coh(X)) for a compact complex manifold X?

Source: https://mathoverflow.net/questions/348596 (Zhaoting Wei, asked 2019-12-18)
Credit: @happyc0der

## The question

Let X be a compact complex manifold and O_X its sheaf of holomorphic functions. The asker calls a
sheaf of O_X-modules F coherent if
1. F is locally finitely generated: for each point x of X there is an open neighbourhood U of x and
   a surjective O_U-module morphism O_U^n ↠ F|_U;
2. for any open subset V of X and any O_V-module morphism f : O_V^m ↠ F|_V, its kernel ker(f) is
   locally finitely generated.

D^b_coh(X) denotes the derived category of complexes of sheaves of O_X-modules with bounded and
coherent cohomologies, and D^b(coh(X)) the derived category of bounded complexes of coherent
O_X-modules. The question quotes Bondal and Van den Bergh, Generators and representability of
functors in commutative and noncommutative geometry (arXiv math/0204218), Section 5.2: If X is
algebraic then it is well-known and easy to prove that D^b(coh(X)) and D^b_coh(X) are equivalent.
We don’t know if the corresponding result is true for the complex analytic case. It then asks: if X
is a compact complex manifold, do we have D^b_coh(X) ≃ D^b(coh(X))?

## Direction

`main` asserts the affirmative answer: for every compact complex manifold X the natural functor
D^b(coh(X)) → D^b_coh(X) is an equivalence. A disproof of `main` (a compact complex manifold for
which this functor is not an equivalence) answers the question in the negative. The asker states
no expected answer; the affirmative direction is chosen because every known case (the algebraic
case, compact complex surfaces, smooth projective manifolds) is affirmative.

## Modelling choices

* Compact complex manifold: a compact Hausdorff space X : Type with charts in Fin n → ℂ (n is the
  complex dimension, any n : ℕ) and complex analytic transition maps
  (IsManifold 𝓘(ℂ, Fin n → ℂ) ω X). Second countability follows from compactness. Connectedness is
  not assumed; both categories and the natural functor split over the finitely many connected
  components, so this changes nothing.
* O_X is Mathlib's smoothSheafRing 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) X ℂ, the sheaf of rings of functions
  that are smooth in the complex sense, which are exactly the holomorphic functions. O_X-modules are
  Mathlib's SheafOfModules over it, on the site of open subsets of X. The restriction F|_V is
  SheafOfModules.over V (sheaves on the slice site over V, that is, on the open subsets of V), and
  O_V^m is SheafOfModules.free (Fin m).
* Locally finitely generated is Mathlib's SheafOfModules.IsFiniteType: an open cover of X with
  finitely many generating sections on each member, that is, an epimorphism from a finite free
  module on each member. Epimorphisms of sheaves of modules are the morphisms that are surjective as
  maps of sheaves.
* Condition 2 is imposed, as the source writes it, on surjections f (the source writes ↠). With
  condition 1 this says that F is of finite presentation (Stacks Project, Tags 01BN and 01BP).
  Serre's definition (Stacks Project, Tag 01BV) asks for the kernel condition for every morphism
  O_V^m → F|_V. On a complex manifold O_X is coherent (Oka's coherence result), so by Tag 01BZ the
  two definitions give the same sheaves: either reading of the source gives the same category
  coh(X).
* D^b(coh(X)) is the bounded derived category of the abelian category coh(X): the bounded complexes
  of coherent sheaves (CbCoh: cochain complexes of O_X-modules whose terms are coherent and vanish
  outside a finite interval; coh(X) is a full subcategory, so these are the bounded complexes in
  coh(X)) localized at the quasi-isomorphisms (qis). Since coh(X) is a weak Serre subcategory of the
  O_X-modules with exact inclusion (Tag 01BY), cohomology computed among coherent sheaves is
  cohomology computed among all O_X-modules, so qis (quasi-isomorphisms of the underlying complexes
  of O_X-modules) are exactly the quasi-isomorphisms of bounded complexes of coherent sheaves.
  Localizing the homotopy category instead gives the same category.
* D^b_coh(X) is DbCoh: the full subcategory of Mathlib's derived category of O_X-modules
  (DerivedCategory, built with HasDerivedCategory.standard) of the objects whose cohomology sheaves
  are coherent and vanish outside a finite interval. By truncation this is equivalent to the
  bounded derived category of O_X-modules with coherent cohomology, which is how Bondal and Van den
  Bergh define D^b_coh(X) (Section 5.1).
* The equivalence is the natural one, as in Bondal and Van den Bergh, Corollary 5.2.2 (the
  canonical functor D^b(coh(X)) → D^b_coh(X) is an equivalence, for surfaces) and in the site's
  restatement. `main` asks for a functor L from CbCoh to DbCoh whose composite with the inclusion of
  DbCoh is isomorphic to the canonical functor (inclusion into complexes of O_X-modules followed by
  DerivedCategory.Q), and that L is a localization functor for qis. The inclusion of DbCoh is fully
  faithful, so such an L is unique up to isomorphism: it is the canonical functor, which lands in
  DbCoh by Tag 01BY. It is a localization functor for qis exactly when the induced functor
  D^b(coh(X)) → D^b_coh(X) is an equivalence of categories. That functor is exact, so this is the
  same as an equivalence of triangulated categories.
* Universes: X : Type and sheaves of modules in the lowest universe; every compact complex manifold
  has a copy in Type.

## Status

Open as far as the source shows. The question has no answers. In comments, one user wrote in 2021
that as far as they knew it had been shown only in low dimension, and that the proof in SGA 6
(Exposé II, Corollary 2.2.2.1) does not seem to work in the analytic setting; in 2024 the same user
wrote that as far as they know the question is still open. Known cases: compact complex surfaces
(Bondal and Van den Bergh, Proposition 5.2.1 and Corollary 5.2.2, restated as Proposition 4.15 of
Macrì and Stellari, arXiv math/0702848) and smooth projective manifolds (Macrì and Stellari,
Proposition 4.14; the algebraic case is SGA 6, Exposé II, Corollary 2.2.2.1).
-/

namespace OMA.S_mo_348596

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff

/-- The structure sheaf O_X: the sheaf of rings of functions on the open subsets of X that are
smooth in the complex sense, that is, holomorphic. -/
noncomputable abbrev structureSheaf (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] :
    Sheaf (Opens.grothendieckTopology (TopCat.of X)) RingCat.{0} :=
  smoothSheafRing 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) X ℂ

/-- Sheaves of O_X-modules. -/
abbrev OMod (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :=
  SheafOfModules.{0} (structureSheaf n X)

/-- Coherence as defined in the source: F is locally finitely generated, and for every open V,
every m and every surjection f : O_V^m → F|_V the kernel of f is locally finitely generated. -/
def IsCoherent (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (F : OMod n X) : Prop :=
  F.IsFiniteType ∧
    ∀ (V : Opens (TopCat.of X)) (m : ℕ)
      (f : SheafOfModules.free (R := (structureSheaf n X).over V) (Fin m) ⟶ F.over V),
      Epi f → (kernel f).IsFiniteType

/-- The derived category of O_X-modules: Mathlib's standard construction, the localization of the
homotopy category of cochain complexes at the quasi-isomorphisms. -/
noncomputable instance (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :
    HasDerivedCategory (OMod n X) :=
  HasDerivedCategory.standard _

/-- D^b_coh(X): the objects of the derived category of O_X-modules whose cohomology sheaves are
coherent and vanish outside a finite interval. -/
def DbCoh (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :
    ObjectProperty (DerivedCategory (OMod n X)) := fun K =>
  (∀ i : ℤ, IsCoherent n X ((DerivedCategory.homologyFunctor (OMod n X) i).obj K)) ∧
  ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
    IsZero ((DerivedCategory.homologyFunctor (OMod n X) i).obj K)

/-- Bounded complexes of coherent sheaves: cochain complexes of O_X-modules whose terms are
coherent and vanish outside a finite interval. -/
def CbCoh (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :
    ObjectProperty (CochainComplex (OMod n X) ℤ) := fun K =>
  (∀ i : ℤ, IsCoherent n X (K.X i)) ∧
  ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → IsZero (K.X i)

/-- Quasi-isomorphisms between bounded complexes of coherent sheaves (quasi-isomorphisms of the
underlying complexes of O_X-modules). -/
def qis (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] :
    MorphismProperty (CbCoh n X).FullSubcategory :=
  (HomologicalComplex.quasiIso (OMod n X) (ComplexShape.up ℤ)).inverseImage (CbCoh n X).ι

/-- For every compact complex manifold X the natural functor D^b(coh(X)) → D^b_coh(X) is an
equivalence: the canonical functor from bounded complexes of coherent sheaves to D^b_coh(X) is a
localization functor for the quasi-isomorphisms. -/
theorem main : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X],
    ∃ L : (CbCoh n X).FullSubcategory ⥤ (DbCoh n X).FullSubcategory,
      Nonempty (L ⋙ (DbCoh n X).ι ≅ (CbCoh n X).ι ⋙ DerivedCategory.Q) ∧
      L.IsLocalization (qis n X) := by
  sorry

end OMA.S_mo_348596

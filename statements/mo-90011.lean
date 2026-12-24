import Mathlib

/-!
# Deducing properness from finite generation of H^i(X, F) over Γ(X, O_X)

Source: https://mathoverflow.net/questions/90011 (Daniel Pomerleano, asked 2012-03-02)
Credit: @happyc0der

## The question

Suppose that X is a quasi-projective variety over a field k and that we further know that for
every coherent sheaf F, H^i(X, F) is finitely generated over Γ(O_X). Is there an example where
the induced morphism X → Spec Γ(O_X) is not proper?

The asker adds that, as a-fortiori noted in comments to MathOverflow question 89473 (Is H^i(X,F)
finitely generated over Γ(O_X) if F is coherent?), there is no such example if all the groups
H^i(X, F) are known to be finitely generated over k.

## Direction

`main` asserts that there is no such example: for every quasi-projective variety X over a field k
such that H^i(X, F) is a finitely generated Γ(X, O_X)-module for every coherent F and every
i ≥ 0, the canonical morphism X → Spec Γ(X, O_X) is proper. This is the direction the only answer
points to. A disproof of `main` is an example, that is, a positive answer to the question.

## Modelling choices

* The field k is an arbitrary field k : Type u, and X : Scheme.{u} comes with its structure
  morphism f : X ⟶ Spec k.
* Quasi-projective variety over k (IsQuasiProjectiveVariety f): X is integral, f is separated,
  locally of finite type and quasi-compact (so of finite type), and f factors as an immersion
  (Mathlib's IsImmersion, a locally closed immersion) into projective n-space over k, for some n,
  followed by the structure morphism of projective space. Projective n-space over k is
  Proj k[x_0, ..., x_n] for the total-degree grading, with structure morphism
  Proj → Spec (degree-zero part) → Spec k. The separatedness and finiteness conditions are
  implied by the immersion and are listed only to match the usual definition of a variety.
* Coherent sheaf: an O_X-module (X.Modules, sheaves of modules over the structure sheaf) that is
  quasi-coherent and of finite type (Mathlib's SheafOfModules.IsQuasicoherent and
  SheafOfModules.IsFiniteType). X is noetherian, so these are exactly the coherent sheaves.
* H^i(X, F) is Mathlib's sheaf cohomology Sheaf.H of the underlying sheaf of abelian groups of F
  on the Zariski site of X, that is, Ext^i from the constant sheaf ℤ in the category of abelian
  sheaves: the right derived functors of global sections on abelian sheaves. These agree with the
  derived functors of global sections on O_X-modules (Hartshorne, Proposition III.2.6).
* The Γ(X, O_X)-module structure on H^i(X, F) is the usual one: a global function a acts by the
  map induced on H^i by multiplication by a on F (on each open U, multiplication by the
  restriction of a to U). cohomologyModule checks the module axioms. In degree 0 this is the
  usual module structure on Γ(X, F).
* Finitely generated is Mathlib's Module.Finite for this module structure. All i : ℕ are
  required, including i = 0 (H^i vanishes for i above the dimension of X anyway).
* The induced morphism is Mathlib's Scheme.toSpecΓ : X ⟶ Spec Γ(X, ⊤), and proper is Mathlib's
  IsProper (separated, of finite type, universally closed). For these X the morphism
  X → Spec Γ(X, O_X) is automatically separated and of finite type (X is separated and of finite
  type over k, and X is noetherian), so properness here amounts to being universally closed.

## Status

The only answer (by user137767, score 1) points to David Rydh's MathOverflow answer 182902,
whose Theorem 2 says that a morphism of finite type between noetherian schemes is proper if and
only if f_* and R^1 f_* preserve coherence. The answer adds that when X is not proper, the
valuative criterion gives non-complete curves that one can deal with directly. A comment by Sasha on the
question suggests considering the relative compactification of X over Spec Γ(O_X): if it differs
from X, it should be easy to produce a coherent sheaf with a non-finitely generated cohomology
group. Rydh's theorem is stated for noetherian schemes, while Spec Γ(X, O_X) is not known to be
noetherian a priori (Γ(X, O_X) need not even be a finitely generated k-algebra for a
quasi-projective variety), so the answer does not settle the question as stated. Open as far as
the source shows.
-/

namespace OMA.S_mo_90011

open AlgebraicGeometry CategoryTheory Opposite Limits

universe u

/-- The total-degree grading on the polynomial ring k[x_0, ..., x_n]. -/
noncomputable abbrev projGrading (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- Projective n-space over the field k: Proj k[x_0, ..., x_n]. -/
noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (projGrading k n) := MvPolynomial.gradedAlgebra
  Proj (projGrading k n)

/-- The structure morphism from projective n-space to Spec k: Proj to the spectrum of the
degree-zero part, followed by the map induced by the inclusion of the constants k. -/
noncomputable def projectiveSpaceToSpec (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  letI : GradedAlgebra (projGrading k n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (projGrading k n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (projGrading k n 0)))

/-- f : X ⟶ Spec k makes X a quasi-projective variety over k: X is integral, f is separated
and of finite type, and f is an immersion into some projective space over k followed by the
structure morphism of that projective space. -/
def IsQuasiProjectiveVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIntegral X ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧
    ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n),
      IsImmersion i ∧ i ≫ projectiveSpaceToSpec k n = f

/-- A coherent O_X-module: quasi-coherent and of finite type (this is coherence on the
noetherian schemes considered here). -/
def IsCoherent {X : Scheme.{u}} (F : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F

/-- The underlying sheaf of abelian groups of an O_X-module, on the Zariski site of X. -/
noncomputable abbrev underlyingAbSheaf {X : Scheme.{u}} (F : X.Modules) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj F

/-- The sheaf cohomology group H^i(X, F). -/
noncomputable abbrev cohomology {X : Scheme.{u}} (F : X.Modules) (i : ℕ) : Type u :=
  Sheaf.H (underlyingAbSheaf F) i

/-- The restriction of a global function a ∈ Γ(X, O_X) to an open set U. -/
noncomputable abbrev restrictGlobal {X : Scheme.{u}} (a : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) :=
  X.presheaf.map (homOfLE le_top).op a

/-- Multiplication by a global function a, as an endomorphism of the underlying abelian sheaf
of F: on an open U it is multiplication by the restriction of a to U. -/
noncomputable def mulByGlobal {X : Scheme.{u}} (F : X.Modules) (a : Γ(X, ⊤)) :
    underlyingAbSheaf F ⟶ underlyingAbSheaf F :=
  ObjectProperty.homMk
    { app := fun U => F.smul (restrictGlobal a U.unop)
      naturality := by
        intro U V i
        have h := F.map_comp_smul i.unop (restrictGlobal a U.unop)
        have hres : X.presheaf.map i.unop.op (restrictGlobal a U.unop) =
            restrictGlobal a V.unop := by
          simp only [restrictGlobal, ← CommRingCat.comp_apply, ← Functor.map_comp]
          rfl
        rw [hres] at h
        exact h.symm }

/-- The Γ(X, O_X)-module structure on H^i(X, F): a global function a acts by the map induced on
cohomology by multiplication by a on F. -/
noncomputable abbrev cohomologyModule {X : Scheme.{u}} (F : X.Modules) (i : ℕ) :
    Module Γ(X, ⊤) (cohomology F i) where
  smul a c := Sheaf.H.map (mulByGlobal F a) i c
  one_smul c := by
    change Sheaf.H.map (mulByGlobal F 1) i c = c
    have h : mulByGlobal F 1 = 𝟙 _ := by
      ext U : 3
      simp [mulByGlobal, restrictGlobal]
      rfl
    rw [h, Sheaf.H.map_id_apply]
  mul_smul a b c := by
    change Sheaf.H.map (mulByGlobal F (a * b)) i c =
      Sheaf.H.map (mulByGlobal F a) i (Sheaf.H.map (mulByGlobal F b) i c)
    have h : mulByGlobal F (a * b) = mulByGlobal F b ≫ mulByGlobal F a := by
      ext U : 3
      simp [mulByGlobal, restrictGlobal]
      rfl
    rw [h, Sheaf.H.map_comp_apply]
  smul_zero a := map_zero (Sheaf.H.map (mulByGlobal F a) i)
  smul_add a c d := map_add (Sheaf.H.map (mulByGlobal F a) i) c d
  add_smul a b c := by
    change Sheaf.H.map (mulByGlobal F (a + b)) i c =
      Sheaf.H.map (mulByGlobal F a) i c + Sheaf.H.map (mulByGlobal F b) i c
    have h : mulByGlobal F (a + b) = mulByGlobal F a + mulByGlobal F b := by
      ext U : 3
      simp [mulByGlobal, restrictGlobal]
      rfl
    rw [h, Sheaf.H.map_add_apply]
  zero_smul c := by
    change Sheaf.H.map (mulByGlobal F 0) i c = 0
    have h : mulByGlobal F 0 = 0 := by
      ext U : 3
      simp [mulByGlobal, restrictGlobal]
      rfl
    have h2 := Sheaf.H.map_add_apply (0 : underlyingAbSheaf F ⟶ underlyingAbSheaf F) 0 c (n := i)
    rw [add_zero, left_eq_add] at h2
    rw [h, h2]

/-- H^i(X, F) is a finitely generated Γ(X, O_X)-module. -/
def IsFGCohomology {X : Scheme.{u}} (F : X.Modules) (i : ℕ) : Prop :=
  letI := cohomologyModule F i
  Module.Finite Γ(X, ⊤) (cohomology F i)

/-- For every field k and every quasi-projective variety X over k such that H^i(X, F) is a
finitely generated Γ(X, O_X)-module for every coherent O_X-module F and every i ≥ 0, the
canonical morphism X → Spec Γ(X, O_X) is proper (so the example asked for does not exist). -/
theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      IsQuasiProjectiveVariety f →
      (∀ F : X.Modules, IsCoherent F → ∀ i : ℕ, IsFGCohomology F i) →
      IsProper X.toSpecΓ := by
  sorry

end OMA.S_mo_90011

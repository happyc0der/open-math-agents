import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2601_11813

open AlgebraicGeometry CategoryTheory Limits Order

noncomputable section

/-- The base scheme `Spec ℂ`. -/
abbrev SpecC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The grading of `ℂ[x_0, ..., x_n]` by total degree. -/
abbrev projectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

instance (n : ℕ) : GradedRing (projectiveGrading n) :=
  MvPolynomial.gradedAlgebra

/-- The structure morphism `ℙⁿ_ℂ ⟶ Spec ℂ`. -/
def projectiveStructureMap (n : ℕ) :
    Proj (projectiveGrading n) ⟶ SpecC :=
  Proj.toSpecZero (projectiveGrading n) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (projectiveGrading n)).comp MvPolynomial.C))

/-- The projective line `ℙ¹_ℂ`. -/
abbrev P1 : Scheme.{0} := Proj (projectiveGrading 1)

/-- The `ℂ`-algebra structure on the stalk at `x` of a scheme over `ℂ`. -/
abbrev stalkAlgebra {X : Scheme.{0}} (toC : X ⟶ SpecC) (x : X) :
    Algebra ℂ (X.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ toC.app ⊤ ≫
    X.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- The `ℂ`-algebra structure on the function field of an integral scheme over `ℂ`. -/
abbrev funcFieldAlgebra {X : Scheme.{0}} [IsIntegral X] (toC : X ⟶ SpecC) :
    Algebra ℂ X.functionField :=
  stalkAlgebra toC (genericPoint X)

/-- Compatibility of the `ℂ`-algebra structures on a stalk and on the function field. -/
abbrev stalkFuncFieldScalarTower {X : Scheme.{0}} [IsIntegral X] (toC : X ⟶ SpecC) (x : X) :
    @IsScalarTower ℂ (X.presheaf.stalk x) X.functionField
      (stalkAlgebra toC x).toSMul inferInstance (funcFieldAlgebra toC).toSMul := by
  let : Algebra ℂ (X.presheaf.stalk x) := stalkAlgebra toC x
  let : Algebra ℂ X.functionField := funcFieldAlgebra toC
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  change (X.presheaf.germ ⊤ (genericPoint X) trivial)
      ((toC.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a)) =
    algebraMap (X.presheaf.stalk x) X.functionField
      ((X.presheaf.germ ⊤ x trivial)
        ((toC.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a)))
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  exact (Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial
    ((toC.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a))).symm

open scoped Classical in
/-- `K_X + 2Y ∼ 0`: some nonzero rational `3`-form `ω = b 0 ∧ b 1 ∧ b 2` on `X` has divisor
exactly `-2Y`, i.e. order `-2` along every prime divisor contained in `Y` and order `0` along
every other prime divisor. At a prime divisor `z` the order of `ω` is the order of the
determinant expressing `b` in a basis `eK` coming from a basis `e` of the Kähler differentials
of the stalk at `z` (free of rank `3` since `X` is smooth). -/
def IsHalfLogCY {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (toC : X ⟶ SpecC) (ι : Y ⟶ X) : Prop :=
  letI := funcFieldAlgebra toC
  ∃ b : Module.Basis (Fin 3) X.functionField (KaehlerDifferential ℂ X.functionField),
    ∀ z : X, coheight z = 1 →
      letI := stalkAlgebra toC z
      letI := stalkFuncFieldScalarTower toC z
      ∀ (e : Module.Basis (Fin 3) (X.presheaf.stalk z)
              (KaehlerDifferential ℂ (X.presheaf.stalk z)))
        (eK : Module.Basis (Fin 3) X.functionField
              (KaehlerDifferential ℂ X.functionField)),
        (∀ i, eK i =
          KaehlerDifferential.map ℂ ℂ (X.presheaf.stalk z) X.functionField (e i)) →
        X.ord (Matrix.det (fun i j : Fin 3 => eK.repr (b j) i)) z =
          if z ∈ Set.range ι.base then -2 else 0

/-- A smooth projective `1/2`-log Calabi-Yau threefold pair `(X, Y)` over `ℂ`: `X` is a smooth
projective threefold (integral, smooth of relative dimension `3`, closed in some `ℙⁿ_ℂ`),
`Y ⊆ X` is a nonempty smooth divisor (a closed subscheme smooth of relative dimension `2`),
and `K_X + 2Y ∼ 0`. -/
structure HalfLogCYPair where
  X : Scheme.{0}
  toC : X ⟶ SpecC
  [isIntegral : IsIntegral X]
  [isLocallyNoetherian : IsLocallyNoetherian X]
  [smooth : SmoothOfRelativeDimension 3 toC]
  projective : ∃ (n : ℕ) (j : X ⟶ Proj (projectiveGrading n)),
    IsClosedImmersion j ∧ j ≫ projectiveStructureMap n = toC
  Y : Scheme.{0}
  ι : Y ⟶ X
  [isClosedImmersion : IsClosedImmersion ι]
  [smoothY : SmoothOfRelativeDimension 2 (ι ≫ toC)]
  nonempty : Nonempty Y
  halfLogCY : IsHalfLogCY toC ι

instance (P : HalfLogCYPair) : IsIntegral P.X := P.isIntegral

instance (P : HalfLogCYPair) : IsLocallyNoetherian P.X := P.isLocallyNoetherian

/-- The configuration space `Y^e = Y ×_ℂ ⋯ ×_ℂ Y` of `e` points on `Y`. -/
abbrev configSpace (P : HalfLogCYPair) (e : ℕ) : Scheme.{0} :=
  widePullback SpecC (fun _ : Fin e => P.Y) (fun _ => P.ι ≫ P.toC)

/-- The `ℂ`-algebra structure on the global sections of a scheme over `ℂ`. -/
abbrev gammaAlgebra {T : Scheme.{0}} (f : T ⟶ SpecC) : Algebra ℂ Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop).hom.toAlgebra

/-- The `Y`-degree of `g : ℙ¹ ⟶ X`: the length over `ℂ` of the scheme-theoretic preimage
`g⁻¹(Y) = ℙ¹ ×_X Y`, i.e. the degree of the divisor `g*Y` when `g(ℙ¹) ⊄ Y`. -/
def yDegree (P : HalfLogCYPair) (g : P1 ⟶ P.X) : ℕ :=
  letI := gammaAlgebra (pullback.fst g P.ι ≫ projectiveStructureMap 1)
  Module.finrank ℂ Γ(pullback g P.ι, ⊤)

/-- `g : ℙ¹ ⟶ X` is a `ℂ`-morphism, birational onto its image (an immersion on a nonempty
open subset), whose image is a rational curve of `Y`-degree `e` meeting `Y` exactly in the
set `Z`. Every rational curve on `X` is the image of such a `g`. -/
def IsAnchoredRationalCurve (P : HalfLogCYPair) (e : ℕ) (Z : Set P.Y) (g : P1 ⟶ P.X) :
    Prop :=
  g ≫ P.toC = projectiveStructureMap 1 ∧
    (∃ U : P1.Opens, Nonempty U ∧ IsImmersion (U.ι ≫ g)) ∧
    yDegree P g = e ∧
    Set.range (pullback.snd g P.ι).base = Z

/-- `Spec ℂ[ε]` with `ε² = 0`. -/
abbrev SpecD : Scheme.{0} := Spec (CommRingCat.of (DualNumber ℂ))

/-- The structure morphism `Spec ℂ[ε] ⟶ Spec ℂ`. -/
def dualToC : SpecD ⟶ SpecC :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))

/-- The closed point `Spec ℂ ⟶ Spec ℂ[ε]` (`ε ↦ 0`). -/
def closedPoint : SpecC ⟶ SpecD :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

/-- `ℙ¹_{ℂ[ε]} = ℙ¹ ×_ℂ Spec ℂ[ε]`. -/
abbrev P1D : Scheme.{0} := pullback (projectiveStructureMap 1) dualToC

/-- The closed fibre `ℙ¹ ⟶ ℙ¹_{ℂ[ε]}`. -/
def closedFiber : P1 ⟶ P1D :=
  pullback.lift (𝟙 P1) (projectiveStructureMap 1 ≫ closedPoint) (by
    have h : closedPoint ≫ dualToC = 𝟙 SpecC := by
      rw [closedPoint, dualToC, ← Spec.map_comp, ← Spec.map_id]
      congr 1
    rw [Category.id_comp, Category.assoc, h, Category.comp_id])

/-- First-order rigidity of the embedded curve `C = g(ℙ¹)` relative to the points `ξ i` of
`C ∩ Y`: every first-order deformation `G` of `g` over `ℂ[ε]` along which some first-order
deformations `s i` of the marked points keep mapping to the fixed points `ξ i` is a
reparametrization `G = g ∘ Φ` by an infinitesimal automorphism `Φ` of `ℙ¹`. For a closed
immersion `g` meeting `Y` transversally in the points `ξ i`, this says exactly
`H⁰(C, N_{C/X}(-Y)) = 0`. -/
def IsRigidRel (P : HalfLogCYPair) {e : ℕ} (ξ : Fin e → (SpecC ⟶ P.Y)) (g : P1 ⟶ P.X) :
    Prop :=
  ∀ (G : P1D ⟶ P.X) (s : Fin e → (SpecD ⟶ P1D)),
    closedFiber ≫ G = g →
    G ≫ P.toC = pullback.fst _ _ ≫ projectiveStructureMap 1 →
    (∀ i, s i ≫ pullback.snd _ _ = 𝟙 SpecD) →
    (∀ i, s i ≫ G = dualToC ≫ ξ i ≫ P.ι) →
    ∃ Φ : P1D ⟶ P1D, Φ ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      closedFiber ≫ Φ = closedFiber ∧ G = Φ ≫ pullback.fst _ _ ≫ g

/-- Corrected statement: the merged version stated the finiteness part of the classical
Clemens conjecture for quintic threefolds, which arXiv:2601.11813 only recalls as background
(its Conjecture 2.1). This is the paper's relative Clemens conjecture (Conjecture 1.1, in the
form of the abstract): for every smooth projective `1/2`-log Calabi-Yau threefold pair `(X, Y)`
over `ℂ` and every `e ≥ 1`, for a very general configuration of `e` points on `Y` (a very
general `ℂ`-point of `Y^e`: one lying in each of countably many dense open subsets, i.e. outside
countably many proper closed subsets), the rational curves of `Y`-degree `e` meeting `Y` exactly
in these points are finitely many, and each of them is a smoothly embedded `ℙ¹` with
`N_{C/X}(-Y) ≅ O(-1) ⊕ O(-1)`, stated as `H⁰(N_{C/X}(-Y)) = 0` (equivalent, as this rank `2`
bundle has degree `-2`).

Why very general: the paper says general (generic in the abstract), but a single dense open
subset of `Y^e` would make the statement false. Take `(ℙ¹ × S, {0} × S)` with `S` a projective K3
surface (a smooth `1/2`-log Calabi-Yau pair, as `dt/t² ∧ σ` has divisor `-2Y`) and `e = 1`. The
rational curves on `S` are infinitely many (Chen-Gounelas-Liedtke), hence Zariski dense, so every
dense open subset of `Y^1 ≅ S` contains a point `s` on a rational curve `R`. The graphs of the
maps `ν ∘ A`, with `ν : ℙ¹ → R` the normalization and `A ∈ PGL₂(ℂ)` such that `ν (A 0) = s`, are
infinitely many curves of `Y`-degree `1` meeting `Y` only at `(0, s)`. For a very general `s` the
only such curve is `ℙ¹ × {s}`, with `N(-Y) ≅ O(-1) ⊕ O(-1)`. In the Fano cases verified in the
paper the curves of fixed `Y`-degree form bounded families, and the two readings agree.

Why configurations: the literal form of Conjecture 1.1 (`Z = C ∩ Y` for a general smooth rational
curve `C` of `Y`-degree `e`) fails for `(ℙ³, Q)` with `Q` a smooth quadric and `e = 4`, a case
covered by Theorem 1.1 (degree `8`), which the paper says proves Conjecture 1.1. A general conic
meets `Q` in `4` coplanar points, and the conics through them in that plane form a pencil of
curves of `Y`-degree `4` meeting `Q` exactly there, each with `N(-Y) ≅ O ⊕ O(-2)`. The
configuration form holds there vacuously, since `4` general points of `Q` are not coplanar. -/
theorem main :
    ∀ (P : HalfLogCYPair) (e : ℕ), 1 ≤ e →
      ∃ U : ℕ → (configSpace P e).Opens, (∀ k, Dense (U k : Set (configSpace P e))) ∧
        ∀ w : SpecC ⟶ configSpace P e,
          w ≫ WidePullback.base (fun _ : Fin e => P.ι ≫ P.toC) = 𝟙 SpecC →
          (∀ k, Set.range w.base ⊆ U k) →
          let ξ : Fin e → (SpecC ⟶ P.Y) := fun i =>
            w ≫ WidePullback.π (fun _ : Fin e => P.ι ≫ P.toC) i
          let Z : Set P.Y := ⋃ i, Set.range (ξ i).base
          {C : Set P.X | ∃ g : P1 ⟶ P.X, IsAnchoredRationalCurve P e Z g ∧
              C = Set.range g.base}.Finite ∧
            ∀ g : P1 ⟶ P.X, IsAnchoredRationalCurve P e Z g →
              IsClosedImmersion g ∧ IsRigidRel P ξ g := by
  sorry

end

end OMA.S_arxiv_2601_11813

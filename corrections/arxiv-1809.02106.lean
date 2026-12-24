import Mathlib

/-!
# Rank 2 local systems and abelian varieties (Conjecture R2)

Source: https://arxiv.org/abs/1809.02106, Conjecture `Conjecture:R2` (Krishnamoorthy and Pál).
Credit: @yhay81

Claim (the paper's Conjecture R2, in the form the site asks for): let X be a smooth, geometrically
connected, quasi-projective variety over a finite field F_q of characteristic p, let l ≠ p be a
prime and let L be a lisse Q̄_l-sheaf of rank 2 on X with determinant Q̄_l(-1) which is irreducible
with infinite geometric monodromy. Then there are a non-empty open U ⊆ X and an abelian scheme
π : A_U → U such that L restricted to U is a direct summand of R¹π_* Q̄_l.

Modelling choices.
* X is an integral scheme with a smooth, geometrically connected structure morphism to Spec k,
  k a finite field. Integrality follows from smoothness and connectedness; it is assumed so that
  the function field K of X exists. Quasi-projective: an immersion into some ℙᴺ over k (the fibre
  product of Spec k and Proj ℤ[x₀, …, x_N] over Spec ℤ) compatible with the maps to Spec k; this
  also makes X separated and of finite type.
* Lisse sheaves through the function field (SGA 1, V.8.2): for X normal and connected, π₁(X, η̄)
  at a geometric generic point η̄ is Gal(K_X/K), where K_X is the union of the finite
  subextensions L of K̄/K for which the normalization of X in L is étale over X. That condition
  is checked on the integral closures of the local rings O_{X,x} in L (`IsUnramifiedOver`). So a
  lisse Q̄_l-sheaf of rank 2 is a continuous ρ : Gal(K̄/K) → GL₂(Q̄_l) that is trivial on every σ
  fixing each such L (`IsUnramifiedRep`). Here Gal(K̄/K) is the group of K-automorphisms of the
  algebraic closure K̄, which restriction identifies with Gal(K^sep/K), with the Krull topology.
  Q̄_l is `PadicAlgCl l` with its l-adic norm; a continuous representation of a compact group into
  GL₂(Q̄_l) has image in GL₂(E) for a finite extension E of Q_l, so this is the usual notion.
* Determinant Q̄_l(-1): det ρ is the inverse of the l-adic cyclotomic character.
* Irreducible: no ρ-stable line in Q̄_l²; Q̄_l is algebraically closed, so this is absolute
  irreducibility.
* Geometric monodromy: the image of π₁(X ⊗ F̄_q) is the image under ρ of the σ fixing the
  algebraic closure of F_q in K̄, which consists of 0 and the roots of unity (`geomGal`).
* Abelian scheme over U: a commutative group object in schemes over U whose structure morphism
  is smooth and proper with geometrically connected fibres (`IsAbelianScheme`).
* R¹π_* Q̄_l is read at η̄: H¹(A_η̄, Q̄_l), the Q̄_l-dual of the l-adic Tate module of the generic
  fibre. The K̄-points of A over U form a commutative group on which σ acts by composing with
  Spec σ (`galAct`). The Tate module is given by a basis: compatible families b j n of l^n-torsion
  points whose products give a bijection from (ℤ/l^n)^r onto the l^n-torsion (`IsTateBasis`).
  M σ is the matrix of σ in this basis, and H¹ carries the contragredient action (`h1Rep`). A
  basis exists for every abelian scheme over U, and M is then determined by it; different bases
  give isomorphic representations.
* Direct summand: there are equivariant linear maps I from L to H¹ and R from H¹ to L with R ∘ I
  the identity.

Not stated here: the sharper conclusion of the paper, R¹π_* Q̄_l ≅ ⊕ (σL|_U)^m over the l-adic
companions σL of L. L is one of its own companions, so for m ≥ 1 it gives the summand form.

Correction: main used to state Fact:extension_of_scalars from the preliminaries of the paper, a
known fact about extending scalars in a K-linear abelian category which mentions no variety,
local system or abelian scheme, so a proof of it settled nothing about the open question the
site poses. main now states Conjecture R2 in the direct summand form of the site, and the
definitions ScalarExt, ScalarExtHom, resFunctor and IsSemisimple, used only by the old main, are
removed.
-/

namespace OMA.S_arxiv_1809_02106

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj

/-- The standard grading of the polynomial ring ℤ[x₀, …, xₙ] by total degree. -/
noncomputable local instance gradedFin (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ) :=
  MvPolynomial.gradedAlgebra

/-- Projective n-space over a scheme S: the fibre product of S and Proj ℤ[x₀, …, xₙ] over the
terminal scheme Spec ℤ. -/
noncomputable abbrev projSpace (n : ℕ) (S : Scheme.{0}) : Scheme.{0} :=
  pullback (terminal.from S)
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ)))

/-- The projection from projective n-space over S to S. -/
noncomputable abbrev projSpaceTo (n : ℕ) (S : Scheme.{0}) : projSpace n S ⟶ S :=
  pullback.fst _ _

/-- X is quasi-projective over k: it has an immersion into some projective space over k
compatible with the structure maps. -/
def IsQuasiProjective {k : Type} [Field k] {X : Scheme.{0}} (sX : X ⟶ Spec (.of k)) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ projSpace N (Spec (.of k))), IsImmersion i ∧ i ≫ projSpaceTo N _ = sX

/-- An algebraic closure K̄ of the function field K of an integral scheme X. -/
abbrev Kbar (X : Scheme.{0}) [IsIntegral X] : Type := AlgebraicClosure X.functionField

/-- The absolute Galois group Gal(K̄/K) of the function field, with the Krull topology. -/
abbrev GalK (X : Scheme.{0}) [IsIntegral X] : Type := Kbar X ≃ₐ[X.functionField] Kbar X

/-- A subextension L of K̄/K is unramified over X: for every point x of X the integral closure
of the local ring O_{X,x} in L is étale over O_{X,x}, that is, the normalization of X in L is
étale over X. -/
def IsUnramifiedOver (X : Scheme.{0}) [IsIntegral X]
    (L : IntermediateField X.functionField (Kbar X)) : Prop :=
  ∀ x : X,
    letI : Algebra (X.presheaf.stalk x) L :=
      ((algebraMap X.functionField L).comp
        (algebraMap (X.presheaf.stalk x) X.functionField)).toAlgebra
    Algebra.Etale (X.presheaf.stalk x) (integralClosure (X.presheaf.stalk x) L)

/-- ρ factors through π₁(X, η̄) = Gal(K_X/K): it is trivial on every σ that fixes every finite
subextension of K̄/K unramified over X. -/
def IsUnramifiedRep {X : Scheme.{0}} [IsIntegral X] {M : Type*} [Monoid M]
    (ρ : GalK X →* M) : Prop :=
  ∀ σ : GalK X,
    (∀ L : IntermediateField X.functionField (Kbar X), FiniteDimensional X.functionField L →
      IsUnramifiedOver X L → ∀ y ∈ L, σ y = y) → ρ σ = 1

/-- The σ in Gal(K̄/K) fixing the algebraic closure of the prime field (hence of F_q) in K̄,
which consists of 0 and the roots of unity. Their image in π₁(X) is the geometric fundamental
group π₁(X ⊗ F̄_q). -/
def geomGal (X : Scheme.{0}) [IsIntegral X] : Set (GalK X) :=
  {σ | ∀ ζ : Kbar X, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → σ ζ = ζ}

/-- The inclusion of ℤ_l into Q̄_l. -/
noncomputable def toQlbar (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* PadicAlgCl l :=
  (algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom

/-- det ρ = Q̄_l(-1): the determinant of ρ is the inverse of the l-adic cyclotomic character,
the character by which Gal(K̄/K) acts on the l-power roots of unity of K̄. -/
def HasCyclotomicInvDet {X : Scheme.{0}} [IsIntegral X] {l : ℕ} [Fact l.Prime]
    (ρ : GalK X →* Matrix (Fin 2) (Fin 2) (PadicAlgCl l)) : Prop :=
  ∀ σ : GalK X,
    (ρ σ).det = toQlbar l ((cyclotomicCharacter (Kbar X) l σ.toRingEquiv)⁻¹ : ℤ_[l]ˣ)

/-- A two-dimensional representation is irreducible: the only stable subspaces are 0 and the
whole space. -/
def IsIrreducibleRep {G F : Type*} [Monoid G] [Field F]
    (ρ : G →* Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∀ W : Submodule F (Fin 2 → F), (∀ σ : G, ∀ v ∈ W, (ρ σ).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The geometric generic point η̄ : Spec K̄ ⟶ X. -/
noncomputable def geomGeneric (X : Scheme.{0}) [IsIntegral X] : Spec (.of (Kbar X)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField (Kbar X))) ≫
    X.fromSpecStalk (genericPoint X)

/-- An abelian scheme over T: a commutative group scheme over T whose structure morphism is
smooth and proper with geometrically connected fibres. -/
def IsAbelianScheme {T : Scheme.{0}} (A : CommGrp (Over T)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- The action of σ in Gal(K̄/K) on the K̄-points of A over U lying over η̄ (morphisms over U
from Spec K̄, mapped to U by t): a point a goes to Spec σ followed by a. -/
noncomputable def galAct {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    {t : Spec (.of (Kbar X)) ⟶ U.toScheme} (ht : t ≫ U.ι = geomGeneric X)
    {A : CommGrp (Over U.toScheme)} (σ : GalK X) (a : Over.mk t ⟶ A.X) :
    Over.mk t ⟶ A.X :=
  Over.homMk (U := Over.mk t) (V := Over.mk t)
    (Spec.map (CommRingCat.ofHom (σ : Kbar X →+* Kbar X))) (by
      show Spec.map _ ≫ t = t
      rw [← cancel_mono U.ι, Category.assoc, ht, geomGeneric, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext y
      exact σ.commutes y) ≫ a

/-- b is a basis of the l-adic Tate module of the commutative group P: b j (n + 1) ^ l = b j n,
and for every n the products of powers of the b j n give a bijection from (ℤ/l^n)^r onto the
l^n-torsion of P. -/
def IsTateBasis {P : Type*} [CommGroup P] (l r : ℕ) (b : Fin r → ℕ → P) : Prop :=
  (∀ j n, b j (n + 1) ^ l = b j n) ∧
    ∀ n, Set.BijOn (fun c : Fin r → ZMod (l ^ n) => ∏ j, b j n ^ (c j).val) Set.univ
      {a | a ^ (l ^ n) = 1}

/-- The action on H¹ = Hom(T_l, Q̄_l) in the dual basis, given the matrices M σ of the action on
the Tate module: the contragredient σ ↦ (M σ⁻¹)ᵀ. -/
noncomputable def h1Rep {G : Type*} [Group G] {l r : ℕ} [Fact l.Prime]
    (M : G → Matrix (Fin r) (Fin r) ℤ_[l]) (σ : G) : Matrix (Fin r) (Fin r) (PadicAlgCl l) :=
  ((M σ⁻¹).map (toQlbar l)).transpose

/-- Conjecture R2 of Krishnamoorthy and Pál, in the direct summand form of the site: for X
smooth, geometrically connected and quasi-projective over a finite field k, a prime l different
from the characteristic and a lisse Q̄_l-sheaf ρ of rank 2 on X with determinant Q̄_l(-1), which is
irreducible with infinite geometric monodromy, there are a non-empty open U of X (t is the lift
of η̄ to U) and an abelian scheme A over U such that ρ is a direct summand of H¹ of the generic
geometric fibre of A, that is, ρ restricted to U is a direct summand of R¹π_* Q̄_l. -/
theorem main :
    ∀ (k : Type) [Field k] [Finite k] (X : Scheme.{0}) [IsIntegral X] (sX : X ⟶ Spec (.of k)),
      Smooth sX → GeometricallyConnected sX → IsQuasiProjective sX →
      ∀ (l : ℕ) [Fact l.Prime], l ≠ ringChar k →
      ∀ ρ : GalK X →* Matrix (Fin 2) (Fin 2) (PadicAlgCl l),
        Continuous ρ → IsUnramifiedRep ρ → HasCyclotomicInvDet ρ → IsIrreducibleRep ρ →
        (ρ '' geomGal X).Infinite →
        ∃ (U : X.Opens) (t : Spec (.of (Kbar X)) ⟶ U.toScheme) (ht : t ≫ U.ι = geomGeneric X)
          (A : CommGrp (Over U.toScheme)), IsAbelianScheme A ∧
          ∃ (r : ℕ) (b : Fin r → ℕ → (Over.mk t ⟶ A.X))
            (M : GalK X → Matrix (Fin r) (Fin r) ℤ_[l]),
            IsTateBasis l r b ∧
            (∀ σ j n, galAct ht σ (b j n) = ∏ i, b i n ^ (PadicInt.toZModPow n (M σ i j)).val) ∧
            ∃ (I : Matrix (Fin r) (Fin 2) (PadicAlgCl l))
              (R : Matrix (Fin 2) (Fin r) (PadicAlgCl l)),
              R * I = 1 ∧ ∀ σ, h1Rep M σ * I = I * ρ σ ∧ R * h1Rep M σ = ρ σ * R := by
  sorry

end OMA.S_arxiv_1809_02106

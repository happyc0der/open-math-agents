import Mathlib

/-!
# p-part of the Brauer group of a complete intersection in char p

Source: https://mathoverflow.net/questions/247624 (asked by tzy on 2016-08-16; CC BY-SA).
Credit: @happyc0der

## The question (quoted)

Let X be a smooth complete intersection of dimension at least 3 over a separably closed
field. Is Br(X) trivial?

This is true for the prime-to-p part. It seems to me that it should also be true in general
but I do not know a proof.

## Status in the source

There are no answers. In the comments Jason Starr writes that he does not see a proof
immediately and suggests two strategies: use SGA 2 to try to extend the Azumaya algebra to
projective space and then use the triviality of the Brauer group of projective space (proved
in Manin's Cubic Forms, among others); or lift first X, then the Brauer class, over the Witt
vectors of the separably closed field, with some care to avoid finite extensions of the Witt
vectors that specialize to inseparable extensions of the field. Daniel Loughran asks whether
the result can be proved over algebraically closed fields. Starr answers that over an
algebraically closed field one can lift to the Witt vectors, make any finite extension of
them and so reduce to characteristic 0, and then use the Lefschetz principle and the
exponential sequence. The asker then asks how one knows that the obstruction to deforming the
Azumaya algebra vanishes. Starr replies that for the prime-to-p part the lifts over the Witt
vectors exist by proper base change in étale cohomology, reading the Brauer group as the
cohomological Brauer group, and that for the p-part there may be a proper base change result
for the fppf site, which he would have to think about further. Nothing in the thread settles
the question.

## What `main` asserts

The affirmative answer, which the asker expects. For every prime p, every separably closed
field k of characteristic p, all natural numbers n ≥ 3 and c, and every smooth complete
intersection X ⊂ P^(n+c) over k of dimension n cut out by c homogeneous forms of positive
degree, the cohomological Brauer group of X is zero. A disproof of `main` (one such X with a
nonzero torsion class in H²_ét(X, G_m)) answers the question in the negative.

`main` states the question as asked, Br(X) = 0. The cohomological Brauer group is a torsion
group, hence the direct sum of its ℓ-primary parts; the asker takes the parts with ℓ ≠ p as
known, so the open content of `main` is the vanishing of the p-primary part Br(X)[p^∞], the
p-part of the title.

## Modelling choices

* Field: a separably closed field k (`IsSepClosed k`) of characteristic p for a prime p
  (`CharP k p`), following the title (in char p) and the asker's reference to the prime-to-p
  part. Characteristic 0 is left out: there such a field is algebraically closed and every
  prime differs from the characteristic, so that case belongs to the part the asker calls
  known.
* Complete intersection: X is the closed subscheme V₊(f₁, ..., f_c) of P^N over k, where
  N = n + c and each fᵢ is homogeneous of some positive degree, and X has dimension
  n = N - c (the topological Krull dimension of its underlying space). Every irreducible
  component of V₊(f₁, ..., f_c) has dimension at least N - c, so this hypothesis says that X
  is nonempty and of pure codimension c in P^N. As the polynomial ring is Cohen-Macaulay, that
  holds exactly when f₁, ..., f_c is a regular sequence, the usual definition of a complete
  intersection. The case c = 0 (X = P^n, whose Brauer group is trivial, as Starr recalls) and
  linear forms are allowed; they are harmless special cases.
* The scheme X: Mathlib has no grading on a quotient ring, so `main` quantifies over a graded
  k-algebra (B, ℬ) with a surjective k-algebra map φ : k[x₀, ..., x_N] → B that sends forms
  of degree m into ℬ m and whose kernel is the ideal (f₁, ..., f_c)
  (`IsGradedPresentation`). Surjectivity and degree preservation force ℬ m = φ(forms of
  degree m), so (B, ℬ) is the graded ring k[x₀, ..., x_N]/(f₁, ..., f_c) and X = Proj ℬ is
  V₊(f₁, ..., f_c) ⊂ P^N. Its structure morphism `structureMorphism ℬ` is
  Proj ℬ → Spec ℬ₀ → Spec k, where ℬ₀ is the image of k.
* Smooth: Mathlib's `Smooth` for the structure morphism, i.e. smooth over k and not merely
  regular; the two differ over imperfect separably closed fields.
* Brauer group: Br(X) is the torsion subgroup of H²_ét(X, G_m), the cohomological Brauer
  group, as Starr suggests in the thread (`brauerGroup`). For a scheme with an ample line
  bundle, such as X, Gabber and de Jong proved that the classes of Azumaya algebras form
  exactly this group, and Grothendieck (Le groupe de Brauer II) proved that H²_ét(X, G_m) is
  a torsion group for regular noetherian X, such as this one. So the choice of definition does
  not change the question.
* Étale cohomology: the site is Mathlib's small étale site of X (schemes étale over X, with
  jointly surjective families as coverings). G_m is the sheafification of the presheaf
  U ↦ Γ(U, O_U)ˣ, written additively (`Gm`). That presheaf is already an étale sheaf, so
  sheafification only replaces it by an isomorphic sheaf; the merged statements mo-285230
  and mo-331481 use the same device. The sheaves take values in abelian groups of the
  universe of X, for which Mathlib provides sheafification and a Grothendieck abelian
  category of étale sheaves, so no universe lift is needed. H² is Mathlib's `Sheaf.H`: the
  group Ext²(ℤ, G_m) from the constant sheaf ℤ in the category of abelian étale sheaves on X,
  which is the second right derived functor of global sections.
-/

namespace OMA.S_mo_247624

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

/-- The presheaf U ↦ Γ(U, O_U)ˣ of units on the small étale site of `X`, written
additively. -/
def unitsPresheaf (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙
    CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

/-- The sheaf G_m on the small étale site of `X`: the sheafification of `unitsPresheaf X`,
which is already a sheaf, so this changes it only up to isomorphism. -/
def Gm (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (unitsPresheaf X)

/-- The étale cohomology group H²_ét(X, G_m). -/
abbrev H2Gm (X : Scheme.{u}) : Type u := (Gm X).H 2

/-- The cohomological Brauer group Br(X): the torsion subgroup of H²_ét(X, G_m). -/
def brauerGroup (X : Scheme.{u}) : AddSubgroup (H2Gm X) :=
  AddCommGroup.torsion (H2Gm X)

/-- The structure morphism Proj ℬ → Spec ℬ₀ → Spec k of the projective scheme of an
ℕ-graded k-algebra. -/
def structureMorphism {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
    (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ] : Proj ℬ ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ℬ 0)))

/-- `φ` presents the graded k-algebra (B, ℬ) as k[x₀, ..., x_N]/(f₁, ..., f_c) with the
grading by degree: `φ` is surjective, sends forms of degree m into ℬ m, and its kernel is the
ideal generated by the fᵢ. Then ℬ m = φ(forms of degree m), and Proj ℬ is the closed
subscheme V₊(f₁, ..., f_c) of P^N over k. -/
structure IsGradedPresentation {k : Type u} [Field k] {N c : ℕ}
    (f : Fin c → MvPolynomial (Fin (N + 1)) k)
    {B : Type u} [CommRing B] [Algebra k B] (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ]
    (φ : MvPolynomial (Fin (N + 1)) k →ₐ[k] B) : Prop where
  /-- `φ` is onto. -/
  surjective : Function.Surjective φ
  /-- `φ` sends forms of degree m into ℬ m. -/
  graded : ∀ m : ℕ, ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k m, φ p ∈ ℬ m
  /-- The kernel of `φ` is the ideal generated by the fᵢ. -/
  ker_eq : RingHom.ker φ = Ideal.span (Set.range f)

end

/-- Smooth complete intersections of dimension at least 3 over a separably closed field of
characteristic p > 0 have trivial cohomological Brauer group. Let k be separably closed of
prime characteristic p, n ≥ 3 and c natural numbers, f₁, ..., f_c forms of positive degree in
k[x₀, ..., x_(n+c)], and (B, ℬ, φ) a graded presentation of k[x₀, ..., x_(n+c)]/(f₁, ..., f_c).
If X = Proj ℬ = V₊(f₁, ..., f_c) has dimension n (so X is a complete intersection) and is
smooth over k, then Br(X) = 0. -/
theorem main :
    ∀ (k : Type u) [Field k] [IsSepClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (n c : ℕ),
      3 ≤ n →
      ∀ (f : Fin c → MvPolynomial (Fin (n + c + 1)) k),
        (∀ i, ∃ e : ℕ, 0 < e ∧ (f i).IsHomogeneous e) →
      ∀ (B : Type u) [CommRing B] [Algebra k B] (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ]
        (φ : MvPolynomial (Fin (n + c + 1)) k →ₐ[k] B),
        IsGradedPresentation f ℬ φ →
        topologicalKrullDim (Proj ℬ) = (n : WithBot ℕ∞) →
        Smooth (structureMorphism ℬ) →
        brauerGroup (Proj ℬ) = ⊥ := by
  sorry

end OMA.S_mo_247624

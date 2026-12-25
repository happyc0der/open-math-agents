import Mathlib

/-!
# Recent ideas in Macaulayfication?

Source: https://mathoverflow.net/questions/188460 (asked by user62384, 2014)
Credit: @happyc0der

The question, quoted from the source:

  Kawasaki has shown that a quasi-projective variety over a field has a Macaulayfication.
  His construction does not preserve the Cohen-Macaulay locus of the original variety, only
  a finite set of points in the Cohen-Macaulay locus. Have there been any recent improvements
  of Kawasaki's result that give Macaulayfications that preserve the entire Cohen-Macaulay
  locus of the original variety?

The only answer (score 2) discusses Gorensteinification, demi-normal projective closures and,
for Q-Gorenstein varieties, a cyclic covering argument; it does not settle the question.

There are five comments, and none of them settles the question either. Under the question,
Walter Neff asks whether there is a Gorensteinification. Jason Starr remarks that to make a
scheme Cohen-Macaulay it suffices to apply a modification so that a given generically finite
morphism to a smooth scheme (for example a linear projection to projective space) becomes a
finite, flat morphism to a smooth scheme, in the manner of Raynaud-Gruson; the problem is that
the morphism to a smooth scheme is not canonical, so the construction cannot be done locally.
Karl Schwede writes that the people he has discussed this with over the years have all agreed
that Kawasaki's construction does not seem to work for this, and that he knows of no one
actively working on it. In a second comment he adds that he does not think a
Gorensteinification is known, that whether one can have a 'rationalification' (rational
singularities) is a question of Kollár, and that some things like this can be done for the
singularities of the minimal model program (he points to the then recent paper of Hacon-Xu in
the log canonical case). Under the answer, Sándor Kovács points out that the cyclic cover is
not birational to the original variety, so it would not give a Gorensteinification. None of the
comments changes what the question asks.

The site restates the question as a yes/no question: does every quasi-projective variety X
over a field admit a Macaulayfication (a proper birational morphism to X from a Cohen-Macaulay
scheme) that is an isomorphism over the entire Cohen-Macaulay locus of X?

`main` asserts the positive answer, the improvement the asker hopes for: for every field k and
every quasi-projective variety X over k there are a scheme Y and a morphism f : Y → X that is a
Macaulayfication of X and an isomorphism over the Cohen-Macaulay locus of X. A disproof of
`main` would answer no. The request for references is not a mathematical claim and is not
stated.

Modelling choices.
* Field: any field k, of any characteristic. The field and all schemes live in one universe.
* Variety: an integral scheme (Mathlib `IsIntegral`) over k whose structure morphism is
  separated and of finite type, as in Stacks, Definition 33.3.1 (Tag 020D). Separatedness and
  finite type are not listed separately because they follow from quasi-projectivity.
* Projective n-space over k: Proj of k[x₀, …, xₙ] graded by total degree, with its structure
  morphism to Spec k through the degree zero part (the same construction as in the merged
  statement mo-238254).
* Quasi-projective over k: the structure morphism p : X → Spec k is an immersion (Mathlib
  `IsImmersion`, a locally closed immersion) into some projective n-space over k followed by the
  structure morphism of that projective space. So X is isomorphic over k to an open subscheme of
  a closed subscheme of projective space, the usual notion over a field.
* Cohen-Macaulay local ring: a Noetherian local ring whose maximal ideal contains a regular
  sequence (Mathlib `RingTheory.Sequence.IsRegular`) whose length equals the Krull dimension
  (`ringKrullDim`). As depth never exceeds dimension for a Noetherian local ring, this says
  depth equals dimension (Stacks, Definition 10.104.1, Tag 00N8). Mathlib has no notion of
  Cohen-Macaulay ring; the same definition is used in the merged statement mo-370534.
* Cohen-Macaulay scheme: locally Noetherian with all local rings Cohen-Macaulay (Stacks,
  Lemma 28.8.2, Tag 02IP; Česnavičius, 1.14).
* Cohen-Macaulay locus CM(X): the set of points of X whose local ring is Cohen-Macaulay.
* Birational: f is an isomorphism over some dense open subset V of X whose preimage is dense
  in Y. This is the sense of Česnavičius, Theorem 5.3 (iv). For f proper and X integral it is
  equivalent to Stacks, Definition 29.51.1 (Tag 01RO), by Lemma 29.51.5 (Tag 0BAC) and the
  separatedness of f; with X integral it also forces Y to be irreducible.
* Macaulayfication: a proper (Mathlib `IsProper`) birational morphism f : Y → X with Y a
  Cohen-Macaulay scheme, as in the site's restatement and in Česnavičius, Theorem 1.6.
* Isomorphism over CM(X): for every open subset U of X contained in CM(X), the restriction
  f⁻¹(U) → U (Mathlib `morphismRestrict`, written f ∣_ U) is an isomorphism. For X of finite
  type over a field, CM(X) is open (X is excellent, EGA IV 7.8.3, and CM-quasi-excellent
  schemes have open Cohen-Macaulay locus, Česnavičius 1.2, 1.3 and 2.8), so this says exactly
  that f is an isomorphism over CM(X); the formulation avoids having to prove openness first.
* No condition is placed on Y beyond the above: Y is automatically of finite type over k,
  since f is proper.

Status: answered yes in the literature. K. Česnavičius, Macaulayfication of Noetherian
schemes, arXiv:1810.04493, Duke Math. J. 170 (2021), no. 7, 1419-1455, Theorem 1.6 (with
Theorem 5.3 and Remark 5.4): every CM-quasi-excellent Noetherian scheme X has a Cohen-Macaulay
scheme X' and a birational projective morphism X' → X that is an isomorphism over CM(X).
A quasi-projective variety is Noetherian and excellent (EGA IV 7.8.3), and quasi-excellent
schemes are CM-quasi-excellent (Example 1.3 there), so the theorem applies; projective
morphisms are proper. Its abstract says that Kawasaki's blowups did not preserve CM(X), which
is the asker's complaint; its section 1.12 adds that earlier work preserved CM(X) only when the
non-Cohen-Macaulay locus X ∖ CM(X) is a disjoint union of points (Faltings, Satz 2, and
Brodmann, section 6.C), and that Kawasaki's Macaulayfications (Trans. Amer. Math. Soc. 352
(2000), Theorem 1.1) were constructed without this condition of being an isomorphism over CM(X).
-/

namespace OMA.S_mo_188460

open AlgebraicGeometry CategoryTheory

universe u

/-- A Cohen–Macaulay local ring: a Noetherian local ring whose maximal ideal contains a
regular sequence of length equal to its Krull dimension (depth equals dimension). -/
def IsCohenMacaulayLocalRing (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧
    ∃ rs : List R, (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R rs ∧ (rs.length : WithBot ℕ∞) = ringKrullDim R

/-- A Cohen–Macaulay scheme: locally Noetherian, with every local ring Cohen–Macaulay. -/
def IsCohenMacaulayScheme (X : Scheme.{u}) : Prop :=
  IsLocallyNoetherian X ∧ ∀ x : X, IsCohenMacaulayLocalRing (X.presheaf.stalk x)

/-- The Cohen–Macaulay locus of `X`: the points whose local ring is Cohen–Macaulay. -/
def cmLocus (X : Scheme.{u}) : Set X :=
  {x | IsCohenMacaulayLocalRing (X.presheaf.stalk x)}

/-- A birational morphism: an isomorphism over a dense open subset of the target whose
preimage is dense in the source. -/
def IsBirationalHom {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ V : X.Opens, Dense (V : Set X) ∧ Dense ((f ⁻¹ᵁ V : Y.Opens) : Set Y) ∧ IsIso (f ∣_ V)

/-- A Macaulayfication of `X`: a proper birational morphism `Y ⟶ X` whose source is a
Cohen–Macaulay scheme. -/
def IsMacaulayfication {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IsProper f ∧ IsBirationalHom f ∧ IsCohenMacaulayScheme Y

/-- `f` is an isomorphism over the Cohen–Macaulay locus of its target: its restriction over
every open subset contained in the Cohen–Macaulay locus is an isomorphism. -/
def IsIsoOverCMLocus {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∀ U : X.Opens, (U : Set X) ⊆ cmLocus X → IsIso (f ∣_ U)

/-- The polynomial ring `k[x₀, …, xₙ]`, graded by total degree. -/
abbrev homogeneousCoordinates (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- The grading of `k[x₀, …, xₙ]` by total degree. -/
noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    GradedAlgebra (homogeneousCoordinates k n) :=
  MvPolynomial.gradedAlgebra

/-- Projective `n`-space over the field `k`, as `Proj k[x₀, …, xₙ]`. -/
noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (homogeneousCoordinates k n)

/-- The structure morphism of projective `n`-space to `Spec k`, through the degree zero part
of its homogeneous coordinate ring. -/
noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  Proj.toSpecZero (homogeneousCoordinates k n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousCoordinates k n 0)))

/-- `p : X ⟶ Spec k` is quasi-projective: it is an immersion into some projective space over
`k` followed by the structure morphism of that projective space. -/
def IsQuasiProjective {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n), IsImmersion i ∧ i ≫ projectiveSpaceMap k n = p

/-- The positive answer: every quasi-projective variety `X` over a field `k` (an integral
scheme with a quasi-projective structure morphism `p`) has a Macaulayfication `f : Y ⟶ X`
that is an isomorphism over the Cohen–Macaulay locus of `X`. -/
theorem main : ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)),
    IsIntegral X → IsQuasiProjective p →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsMacaulayfication f ∧ IsIsoOverCMLocus f := by
  sorry

end OMA.S_mo_188460

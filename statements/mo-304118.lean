import Mathlib

/-!
# K-forms with good reduction outside primes depending only on g, for CM by a maximal order

Source: https://mathoverflow.net/questions/304118
Asked by Vesselin Dimitrov (MathOverflow, 2018-07-02; CC BY-SA). Credit: @happyc0der

## The question

The asker recalls (attributing it to Weber and to Granville and Stark) that an elliptic curve
E over a number field K whose endomorphism ring End(E) is the full ring of integers of an
imaginary quadratic field is K̄-isomorphic to an elliptic curve E' over K (a K-form of E) with
good reduction at every prime of K of residual characteristic outside {2, 3}. The proof sketched
in the question first reduces to K = H, the Hilbert class field of k = End(E) ⊗ ℚ, writes down a
Weierstrass model built from the Weber functions γ₂ and γ₃ with unit discriminant over the ring of
integers of the ray class field F of k modulo 6, and uses that F/H ramifies only above 2 and 3.
The question, in its final revision, is:

  My question is how all of this is supposed to extend to g-dimensional abelian varieties A/K
  with End(A) equal to the full integer ring O_E of a CM field E of degree 2g.
  Is there an abelian variety A'/K over K that is K̄-isomorphic to A/K and has an everywhere
  good reduction outside some fixed finite set S_g ⊂ Spec ℤ of residual characteristics that
  depends on g alone?

The question ends with a request for a reference, which is not formalized.

## What `main` states

For every g ≥ 1 there is a finite set S of natural numbers such that for every number field K
and every abelian variety A over K of dimension g with End_K(A) ≅ O_E for some CM field E with
[E : ℚ] = 2g, there is an abelian variety A' over K whose base change to an algebraic closure of
K is isomorphic to that of A, and which has good reduction at every nonzero prime v of O_K whose
residue characteristic is not in S. This is the affirmative answer, which the asker's g = 1 case
(with S = {2, 3}) suggests; a disproof of `main` answers the question in the negative.

## Modelling choices

* Abelian variety over a base B: a commutative group object A of schemes over B (Mathlib's
  `CommGrp (Over B)`, for the cartesian monoidal structure given by fibre products) whose structure
  morphism is smooth, proper and geometrically connected (`IsAbelianScheme`), exactly as in the
  merged statements mo-466015 and mo-352457. Over Spec K this is an abelian variety over K, and
  over the spectrum of a discrete valuation ring it is an abelian scheme. Commutativity is
  automatic for abelian varieties, so nothing is lost. The dimension g is the Krull dimension of
  the underlying topological space of A, as in mo-466015.
* End(A) is read as End_K(A): the ring of endomorphisms of A as a group scheme over K
  (`EndAdd`, copied from the merged statement mo-298614: addition comes from the group law of A,
  multiplication is composition). The hypothesis is a ring isomorphism End_K(A) ≅ O_E for some CM
  field E (Mathlib's `NumberField.IsCMField`: totally complex and quadratic over its maximal real
  subfield) with [E : ℚ] = 2g. The reading over K is forced by the asker's own g = 1 claim. Its
  proof reduces to K = H (earlier revisions of the question say: we have H ⊂ K), and End_K(E) ≅
  O_k does give k ⊂ K (endomorphisms act on the invariant differential) and then H = k(j(E)) ⊂ K.
  Under the geometric reading (endomorphisms over K̄) the g = 1 claim would be false: over K = ℚ
  the curve 49a1, with j = -3375, has geometric endomorphism ring the maximal order of ℚ(√-7);
  its ℚ-forms are its quadratic twists, and each of them has bad reduction at 7, because 7 ramifies
  in ℚ(√-7): some element of the inertia group at 7 acts on the geometric endomorphisms through
  the nontrivial automorphism of ℚ(√-7), so inertia cannot act trivially on a Tate module, as good
  reduction would require (49a1 has minimal discriminant -7³ and conductor 7²). For g = 1,
  End_K(E) ≅ O_k also gives End_K̄(E) = O_k, since O_k is a maximal order. For g ≥ 2,
  End_K(A) ≅ O_E need not force A to stay simple over K̄ (for instance when the CM type is not
  primitive); such A are included, since End(A) of an abelian variety over K means End_K(A).
* K̄-isomorphic: the base changes of A' and A along K → AlgebraicClosure K are isomorphic as
  group schemes. An isomorphism of the underlying varieties can be composed with a translation to
  fix the origin and is then a homomorphism by rigidity, so this is the usual notion of a K-form.
  The asker's comment confirms that K stays fixed and that A' is a K-form over the same K.
* Good reduction at a nonzero prime v of O_K (a term of `HeightOneSpectrum (𝓞 K)`): A' is, up to
  isomorphism of group schemes, the generic fibre of an abelian scheme over the localization of O_K
  at v (Mathlib's `valuationSubringAtPrime`, a valuation subring of K), as in mo-466015.
* The residual characteristic of v is `ringChar (𝓞 K ⧸ v.asIdeal)`, a prime number. S is a
  finite set of natural numbers; members that are not prime are harmless.
* Quantifier order: for all g there is S, and then for all K, all A and all E there is A'. So S
  depends on g alone, as asked.
* The hypothesis 0 < g mirrors the source (g is a dimension and [E : ℚ] = 2g); it is implied
  anyway, since a number field has positive degree.

## Status

Open. The question has no answers and three comments. Will Sawin notes that a quadratic twist of
a curve with CM by the full ring keeps CM by the full ring; the asker then revised the question to
ask for a K-form over the same field K. The asker states that g = 1 holds with S_1 = {2, 3}
(Weber; Granville and Stark) and that the case of general g seems untreated in the literature.
-/

namespace OMA.S_mo_304118

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain

universe u

noncomputable section

/-- An abelian scheme over `B`: a commutative group scheme over `B` whose structure morphism is
smooth, proper and geometrically connected. Over the spectrum of a field this is an abelian
variety. -/
def IsAbelianScheme {B : Scheme.{u}} (A : CommGrp (Over B)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- Good reduction at a valuation subring `V` of `K`: `A` is isomorphic, as a group scheme over
`K`, to the generic fibre of an abelian scheme over `V`. -/
def HasGoodReductionAt {K : Type u} [Field K] (A : CommGrp (Over (Spec (.of K))))
    (V : ValuationSubring K) : Prop :=
  ∃ B : CommGrp (Over (Spec (.of (↥V)))),
    IsAbelianScheme B ∧ Nonempty
      (((Over.pullback (Spec.map (CommRingCat.ofHom V.subtype))).mapCommGrp).obj B ≅ A)

/-- Base change of a group scheme over `K` to the algebraic closure of `K`. -/
def toAlgClosure {K : Type u} [Field K] (A : CommGrp (Over (Spec (.of K)))) :
    CommGrp (Over (Spec (.of (AlgebraicClosure K)))) :=
  ((Over.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).mapCommGrp).obj A

/-- The group-scheme endomorphisms of a commutative group scheme over `K`, written additively. -/
abbrev EndAdd {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) : Type _ :=
  Additive (G.toGrp ⟶ G.toGrp)

/-- Endomorphisms form a commutative group under the pointwise group law of `G`. -/
instance {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) :
    CommGroup (G.toGrp ⟶ G.toGrp) :=
  inferInstanceAs
    (CommGroup ((yonedaCommGrpGrpObj G).obj (Opposite.op G.toGrp)))

/-- The endomorphism ring: addition from the group law, multiplication `f * g` is the composite
`g ≫ f`, that is `f ∘ g`. -/
instance {K : Type u} [Field K] (G : CommGrp (Over (Spec (.of K)))) :
    Ring (EndAdd G) where
  one := .ofMul (𝟙 _)
  mul f g := .ofMul (Additive.toMul g ≫ Additive.toMul f)
  one_mul f := by
    change Additive.ofMul (Additive.toMul f ≫ 𝟙 _) = f
    simp
  mul_one f := by
    change Additive.ofMul (𝟙 _ ≫ Additive.toMul f) = f
    simp
  mul_assoc f g h := by
    change Additive.ofMul (Additive.toMul h ≫ Additive.toMul g ≫ Additive.toMul f) =
      Additive.ofMul ((Additive.toMul h ≫ Additive.toMul g) ≫ Additive.toMul f)
    simp [Category.assoc]
  zero_mul f := by
    change Additive.ofMul (Additive.toMul f ≫ (1 : G.toGrp ⟶ G.toGrp)) = 0
    congr 1
    exact MonObj.comp_one (M := G.toGrp) (Additive.toMul f)
  mul_zero f := by
    change Additive.ofMul ((1 : G.toGrp ⟶ G.toGrp) ≫ Additive.toMul f) = 0
    congr 1
    exact MonObj.one_comp (M := G.toGrp) (N := G.toGrp) (Additive.toMul f)
  left_distrib f g h := by
    change Additive.ofMul ((Additive.toMul g * Additive.toMul h) ≫ Additive.toMul f) =
      (Additive.ofMul (Additive.toMul g ≫ Additive.toMul f) +
        Additive.ofMul (Additive.toMul h ≫ Additive.toMul f))
    have : (Additive.toMul g * Additive.toMul h) ≫ Additive.toMul f =
        (Additive.toMul g ≫ Additive.toMul f) * (Additive.toMul h ≫ Additive.toMul f) := by
      exact MonObj.mul_comp (M := G.toGrp) (N := G.toGrp)
        (Additive.toMul g) (Additive.toMul h) (Additive.toMul f)
    simp [this]
  right_distrib f g h := by
    change Additive.ofMul (Additive.toMul h ≫ (Additive.toMul f * Additive.toMul g)) =
      (Additive.ofMul (Additive.toMul h ≫ Additive.toMul f) +
        Additive.ofMul (Additive.toMul h ≫ Additive.toMul g))
    have : Additive.toMul h ≫ (Additive.toMul f * Additive.toMul g) =
        (Additive.toMul h ≫ Additive.toMul f) * (Additive.toMul h ≫ Additive.toMul g) := by
      exact MonObj.comp_mul (M := G.toGrp)
        (Additive.toMul h) (Additive.toMul f) (Additive.toMul g)
    simp [this]

/-- For every `g ≥ 1` there is a finite set `S` of natural numbers such that every `g`-dimensional
abelian variety `A` over a number field `K` with `End_K(A) ≅ O_E`, for a CM field `E` of degree
`2g`, has a `K`-form `A'` (isomorphic to `A` over an algebraic closure of `K`) with good reduction
at every prime of `K` whose residue characteristic is not in `S`. -/
theorem main :
    ∀ g : ℕ, 0 < g → ∃ S : Finset ℕ,
      ∀ (K : Type u) [Field K] [NumberField K] (A : CommGrp (Over (Spec (.of K)))),
        IsAbelianScheme A → topologicalKrullDim A.X.left = (g : WithBot ℕ∞) →
        (∃ (E : Type u) (_ : Field E) (_ : NumberField E), IsCMField E ∧
          Module.finrank ℚ E = 2 * g ∧ Nonempty (EndAdd A ≃+* 𝓞 E)) →
        ∃ A' : CommGrp (Over (Spec (.of K))), IsAbelianScheme A' ∧
          Nonempty (toAlgClosure A' ≅ toAlgClosure A) ∧
          ∀ v : HeightOneSpectrum (𝓞 K), ringChar (𝓞 K ⧸ v.asIdeal) ∉ S →
            HasGoodReductionAt A' (v.valuationSubringAtPrime K) := by
  sorry

end

end OMA.S_mo_304118

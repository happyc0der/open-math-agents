import Mathlib

/-!
# Subquotients of abelian varieties with good reduction

Source: https://mathoverflow.net/questions/337494
Asked by ybilu (MathOverflow, 2019-08-02; CC BY-SA). Credit: @happyc0der

## The question

The body of the question opens with a quoted statement:

  Let B be an abelian variety over a DVR with good reduction, and let A be a subquotient of B.
  Then A has good reduction.

The asker continues: I know a proof of this statement using Neron-Ogg-Shafarevich. Is there a
more direct argument (e.g. not mentioning Galois action)?

The question has no answers. Its comments (2019-08-02 to 2019-08-04) say the following.
R. van Dobben de Bruyn: Serre and Tate write that this corollary was known to Koizumi and
Shimura; he could not obtain their article, which is indexed by MathSciNet (MR116017), and the
review strongly suggests a direct argument, with no mention of Galois actions. anon: the
Koizumi-Shimura paper is in Shimura's Collected Works; they show that if there is a surjective
homomorphism from A to B and A has good reduction, then so does B; written in 1959, it looks
geometric and direct but makes unpleasant reading today, and a modern version must be possible.
Daniel Litt sees an easy argument in equal characteristic zero but not in mixed characteristic:
it suffices to treat quotients and subvarieties separately, by duality it is enough to treat
subvarieties, and for a subvariety the closure of its generic fibre is a group scheme, hence
smooth in characteristic zero. naf (addressed as ulrich): the normalisation of the closure of
the generic fibre probably works in general. anon: BLR (Bosch-Lütkebohmert-Raynaud) use Néron
models; the challenge is to find a direct proof not using Néron models; Koizumi and Shimura
did, so it should be possible. Litt agrees with naf (probably even without normalization) but
does not see a proof that the special fibre is smooth in positive characteristic. naf: the
special fibre will not be reduced in general, which is why one needs to normalize. Asked by Litt
for an example in the case at hand (an abelian subvariety of the generic fibre of an abelian
scheme over a DVR), naf points to item 2) on p. 132 of the paper at
projecteuclid.org/euclid.ant/1513797226 for how to construct such examples; asked by Litt
whether these examples are the closures of their own generic fibres, Laurent Moret-Bailly
answers yes, since they are flat over the base. Two further comments, on whether the question
belongs to a flood of similar posts by new users, do not concern the mathematics.

## What `main` states

`main` states the quoted claim: for every discrete valuation ring `R` with fraction field `K`
and all abelian varieties `A` and `B` over `K`, if `B` has good reduction (it is the generic
fibre of an abelian scheme over `R`) and `A` is a subquotient of `B`, then `A` has good
reduction.

The question itself asks for a more direct argument for this claim than the one by the
Néron-Ogg-Shafarevich criterion, for example one not mentioning Galois actions. A request for a
proof of a particular kind is not a mathematical proposition and cannot be stated in Lean, so,
as for mo-81945 (where the asker asks how a known proof goes), `main` states the underlying
claim. The claim is a known theorem: the asker knows a proof by the Néron-Ogg-Shafarevich
criterion, and according to the comments it appears as a corollary in the paper of Serre and
Tate on good reduction, who say that it was known to Koizumi and Shimura (see Background). A
proof of `main` proves the claim by whatever method; `main` is not expected to be disprovable.

## Modelling choices

* `R : Type u` is a commutative domain with `IsDiscreteValuationRing R` (in Mathlib: a local
  principal ideal ring that is not a field). As in the source, which says only DVR, nothing
  else is assumed: `R` need not be complete or henselian, and its residue field may be
  imperfect, of any characteristic. `K : Type u` is a field with an `R`-algebra structure that
  makes it a fraction field of `R` (`IsFractionRing R K`). All schemes live in universe `u`.
* Group schemes over a scheme `T` are group objects of `Over T` for its cartesian monoidal
  structure, given by fibre products over `T` (Mathlib's `Grp (Over T)`), as in the accepted
  statements mo-99670 and mo-163697. Morphisms are homomorphisms of group schemes over `T`; for
  such a morphism `f`, `f.hom.hom.left` is the underlying morphism of schemes.
* Abelian variety over `K` (Stacks Tag 03RO; the conditions used in mo-333406): a group scheme
  over `K` whose structure morphism is proper and geometrically integral. Smoothness and
  commutativity are automatic (Mathlib proves commutativity:
  `AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`) and are not imposed.
  The dimension is not fixed; the trivial group counts.
* Abelian scheme over `T` (Mumford, GIT, Definition 6.1, as in mo-99670 and mo-163697): a group
  scheme over `T` whose structure morphism is smooth and proper with geometrically connected
  fibres (`GeometricallyConnected`: every base change to the spectrum of a field is connected).
* Good reduction, as defined on the Left to Solve page of this problem: there is an abelian
  scheme `𝒜` over `Spec R` whose generic fibre `𝒜 ×_{Spec R} Spec K`, with the base changed
  group law, is isomorphic to `A` as a group scheme over `K`. The base change is the functor
  that pullback along `Spec K → Spec R` induces on group objects (`baseChange`, as in
  mo-99670). By rigidity, an isomorphism of `K`-schemes between abelian varieties becomes an
  isomorphism of group schemes after composing with a translation, so asking only for an
  isomorphism of schemes would give the same notion.
* Subquotient. The source does not define the word. For abelian varieties it can be read as a
  quotient of an abelian subvariety of `B` (the reading on the Left to Solve page) or as an
  abelian subvariety of a quotient of `B`. `IsSubquotient A B` is the disjunction of the two,
  so `main` asserts the claim under both readings and implies it under either.
  - An abelian subvariety of an abelian variety `B` is given by an abelian variety `C` and a
    homomorphism `C → B` that is a closed immersion.
  - A quotient of an abelian variety `C` is given by a homomorphism `C → A` onto an abelian
    variety `A` that is surjective on underlying spaces (Mathlib's
    `AlgebraicGeometry.Surjective`). Any kernel is allowed, so quotients by finite subgroup
    schemes (isogenies) are included; `A` is then isomorphic to `C` modulo the kernel.
  - `IsQuotientOfAbelianSubvariety A B`: some abelian variety `C` has a closed immersion
    homomorphism `C → B` and a surjective homomorphism `C → A`.
  - `IsAbelianSubvarietyOfQuotient A B`: some abelian variety `D` has a surjective homomorphism
    `B → D` and a closed immersion homomorphism `A → D`.
  The two readings agree up to isogeny: under either one, a subquotient of `B` is isogenous to
  an abelian subvariety of `B` (Poincaré reducibility), and an abelian subvariety of `B` is a
  subquotient under both. Good reduction is invariant under isogeny (see Background), so the
  claim has the same content under both readings.
* The hypotheses that `A` and `B` are abelian varieties mirror the source. The one on `B` is
  implied by good reduction. The one on `A` is needed: in characteristic `p`, the unit section
  of the infinitesimal group scheme `α_p` is a surjective homomorphism from the trivial
  abelian variety (`α_p` has a single point), so without it `α_p`, which is not smooth and so
  cannot have good reduction, would be a subquotient of the trivial abelian variety.

## Background (not from the source, not checked in Lean)

* J.-P. Serre and J. Tate, Good reduction of abelian varieties, Ann. of Math. 88 (1968), prove
  the criterion of Néron-Ogg-Shafarevich: an abelian variety over the fraction field of a
  discrete valuation ring has good reduction if and only if, for some (equivalently every)
  prime `l` different from the residue characteristic, the inertia group acts trivially on its
  `l`-adic Tate module. The claim follows at once, which is presumably the proof the asker has
  in mind: the Tate module of an abelian subvariety of `B` is a Galois submodule of that of
  `B`, a surjective homomorphism `B → A` induces a Galois equivariant surjection of rational
  Tate modules, and isogenous abelian varieties have isomorphic rational Tate modules. The
  proof of the criterion uses Néron models, which exist over every discrete valuation ring
  (S. Bosch, W. Lütkebohmert and M. Raynaud, Néron Models, 1990). Exact theorem numbers and the
  precise generality assumed by Serre and Tate were not re-checked against the texts.
* According to the comments, Serre and Tate state the claim as a corollary of the criterion and
  credit it to S. Koizumi and G. Shimura, On specializations of abelian varieties, Sci. Papers
  College Gen. Ed. Univ. Tokyo 9 (1959), 187-211 (MR116017), who show directly that good
  reduction passes to quotients.
-/

namespace OMA.S_mo_337494

open CategoryTheory AlgebraicGeometry

universe u

/-- Schemes over `Spec R`, with the cartesian monoidal structure given by fibre products over
`Spec R`. -/
abbrev SchemeOver (R : Type u) [CommRing R] := Over (Spec (CommRingCat.of R))

/-- An abelian variety over the field `K` (Stacks Tag 03RO): a group scheme over `K` whose
structure morphism is proper and geometrically integral. -/
def IsAbelianVariety {K : Type u} [Field K] (A : Grp (SchemeOver K)) : Prop :=
  IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

/-- An abelian scheme over `T` (Mumford, GIT, Definition 6.1): a group scheme over `T` whose
structure morphism is smooth and proper with geometrically connected fibres. -/
def IsAbelianScheme {T : Scheme.{u}} (A : Grp (Over T)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- Base change of group schemes along `Spec R ⟶ Spec S`, the morphism induced by
`φ : S →+* R`: the underlying scheme of the image of `𝒜` is the fibre product
`𝒜 ×_{Spec S} Spec R`, with the induced group law. -/
noncomputable abbrev baseChange {R S : Type u} [CommRing R] [CommRing S] (φ : S →+* R) :
    Grp (SchemeOver S) ⥤ Grp (SchemeOver R) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp

/-- `A` has good reduction relative to `R`: it is isomorphic, as a group scheme over `K`, to
the generic fibre of an abelian scheme over `Spec R` (its base change along the morphism
`Spec K ⟶ Spec R` induced by `algebraMap R K`). -/
def HasGoodReduction (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
    (A : Grp (SchemeOver K)) : Prop :=
  ∃ 𝒜 : Grp (SchemeOver R), IsAbelianScheme 𝒜 ∧
    Nonempty ((baseChange (algebraMap R K)).obj 𝒜 ≅ A)

/-- `A` is a quotient of an abelian subvariety of `B`: some abelian variety `C` has a
homomorphism `i : C ⟶ B` that is a closed immersion and a homomorphism `q : C ⟶ A` that is
surjective on underlying spaces. -/
def IsQuotientOfAbelianSubvariety {K : Type u} [Field K] (A B : Grp (SchemeOver K)) : Prop :=
  ∃ (C : Grp (SchemeOver K)) (i : C ⟶ B) (q : C ⟶ A), IsAbelianVariety C ∧
    IsClosedImmersion i.hom.hom.left ∧ Surjective q.hom.hom.left

/-- `A` is an abelian subvariety of a quotient of `B`: some abelian variety `D` has a
homomorphism `p : B ⟶ D` that is surjective on underlying spaces and a homomorphism
`j : A ⟶ D` that is a closed immersion. -/
def IsAbelianSubvarietyOfQuotient {K : Type u} [Field K] (A B : Grp (SchemeOver K)) : Prop :=
  ∃ (D : Grp (SchemeOver K)) (p : B ⟶ D) (j : A ⟶ D), IsAbelianVariety D ∧
    Surjective p.hom.hom.left ∧ IsClosedImmersion j.hom.hom.left

/-- `A` is a subquotient of `B`, in either reading: a quotient of an abelian subvariety of `B`,
or an abelian subvariety of a quotient of `B`. -/
def IsSubquotient {K : Type u} [Field K] (A B : Grp (SchemeOver K)) : Prop :=
  IsQuotientOfAbelianSubvariety A B ∨ IsAbelianSubvarietyOfQuotient A B

/-- Let `R` be a discrete valuation ring with fraction field `K`. If an abelian variety `B`
over `K` has good reduction and the abelian variety `A` is a subquotient of `B`, then `A` has
good reduction. -/
theorem main :
    ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
      [Algebra R K] [IsFractionRing R K] (A B : Grp (SchemeOver K)),
      IsAbelianVariety A → IsAbelianVariety B → HasGoodReduction R K B → IsSubquotient A B →
        HasGoodReduction R K A := by
  sorry

end OMA.S_mo_337494

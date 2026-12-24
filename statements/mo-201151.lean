import Mathlib

/-!
# Non-embeddable varieties

Source: https://mathoverflow.net/questions/201151
Asked by Chris Lazda (MathOverflow, 2015-03-26; CC BY-SA). Credit: @happyc0der

## The question

Let k be a perfect field of characteristic p > 0 and 𝒱 a complete discrete valuation ring with
residue field k and quotient field K of characteristic 0. A k-variety X is called realisable or
embeddable if there are a smooth formal 𝒱-scheme 𝔛, topologically of finite type, and a locally
closed immersion X ↪ 𝔛 such that the closure of X in 𝔛 is proper over k. The asker adds that one
could strengthen this to the existence of a smooth and proper 𝒱-scheme 𝔛 and a locally closed
embedding X ↪ 𝔛. Every variety is locally embeddable, since affine varieties are embeddable. The
question, in the asker's words: does anyone know of an example of a non-embeddable variety over k
(for either the stronger or slightly weaker notion of embeddability)? The asker remarks that there
are non-quasi-projective varieties and non-liftable smooth projective varieties, but that being
non-embeddable is much stronger, and asks as a follow-up whether anything is known if isometric
extensions of K are allowed. The question has no answers on MathOverflow.

## What `main` states

`main` asserts that the answer is yes for the stronger notion: for some k and 𝒱 as above there is
a k-variety X that admits no locally closed immersion over 𝒱 into a smooth proper 𝒱-scheme
(`StronglyEmbeddable`). A proof of `main` exhibits such an example. A disproof shows that for
every such k and 𝒱 every k-variety is embeddable in the strong sense, hence also in the weak sense
(use the formal completion of 𝔛 along its special fibre), so the question would have a negative
answer for both notions. Conversely, an example for the weak notion is also an example for the
strong notion. So `main` holds exactly when the question has a positive answer for at least one of
the two notions.

## Modelling choices

* Only the strong notion is formalized. Mathlib has no formal schemes, so the weak notion (smooth
  formal 𝒱-schemes, topologically of finite type) cannot be stated. The asker accepts an example
  for either notion.
* Variety follows the convention of the asker's papers on this subject (Lazda and Pál, Rigid
  cohomology over Laurent series fields I, arXiv:1411.7000: a variety always means a separated
  scheme of finite type). A k-variety is a scheme X with a morphism f : X ⟶ Spec k that
  is separated, locally of finite type and quasi-compact (`IsVariety`). Reducedness and
  irreducibility are not required. Separatedness is essential: a strongly embeddable scheme is
  separated over k, since immersions and proper morphisms are separated. Without it, any
  non-separated scheme of finite type, such as the affine line with a doubled origin, would be a
  trivial example.
* k is the residue field `ResidueField V` of 𝒱 itself (𝒱 is the Lean variable V). V is a domain
  with `IsDiscreteValuationRing V`, complete for the adic topology of its maximal ideal
  (`IsAdicComplete (maximalIdeal V) V`), whose fraction field has characteristic zero
  (`CharZero (FractionRing V)`). Its residue field is perfect (`PerfectField`) of characteristic
  p for a prime p (`CharP`).
* `StronglyEmbeddable V X f` says: there are a scheme 𝔛 with a smooth (`Smooth`) and proper
  (`IsProper`) morphism g : 𝔛 ⟶ Spec V and a locally closed immersion (`IsImmersion`)
  i : X ⟶ 𝔛 over V, that is, i ≫ g equals f followed by the closed immersion Spec k ⟶ Spec V
  induced by the residue map V ⟶ k. As in the source's parenthetical, the strong notion imposes
  no condition on the closure of X. None is needed: i factors through the special fibre of 𝔛,
  a closed subscheme of 𝔛 that is proper over k, so the closure of X lies in it and is proper
  over k.
* k and 𝒱 are quantified existentially. The question asks for an example, and an example over
  one such 𝒱, stating over which 𝒱, answers it. The negation of `main` says that there is no
  example over any such 𝒱.
* The follow-up on isometric extensions of K is not formalized.
* V is in `Type` and all schemes are in `Scheme.{0}`. This loses nothing: natural examples live
  there (for instance V = ℤ_[p] with k = 𝔽_p), and 𝔛 ranges over the universe of V, which
  suffices since a smooth proper V-scheme is of finite type over V.

## Background (not from the source, not checked in Lean)

Classical results appear to settle `main` in the direction stated. A quasi-compact regular scheme
with affine diagonal has an ample family of line bundles (The Stacks Project, Lemma 31.17.8, Tag
0GML; schemes with such a family are called divisorial, after Borelli, Divisorial varieties,
Pacific J. Math. 13 (1963), and SGA 6, Exposé II, 2.2), and such a family restricts to an ample
family on any quasi-compact locally closed subscheme. If i : X ⟶ 𝔛 is as in
`StronglyEmbeddable`, then i factors through an immersion of X into the special fibre of 𝔛, a
smooth proper k-scheme, so X would have an ample family of line bundles. A complete integral
variety of positive dimension on which every line bundle is trivial has no such family: its
nonzero global functions are units, so the non-vanishing locus of a section is empty or all of X,
and X is not affine. Complete toric threefolds on which every line bundle is trivial exist:
Fulton's threefold (Introduction to toric varieties, 1993, pp. 25-26, 72) and Eikelberg's threefold
(The Picard group of a compact toric variety, Results Math. 22 (1992), Example 3.5); see Payne,
Toric vector bundles, branched covers of fans, and the resolution property, J. Algebraic Geom. 18
(2009), Examples 4.10 and 4.11. The computation is combinatorial, so these threefolds exist over
every field, and over every 𝒱 as above (for instance 𝒱 = ℤ_[p]) they would not be embeddable in
the strong sense. As formal schemes are separated in the asker's convention, they would not be
embeddable in the weak sense either. This argument does not appear on MathOverflow.
-/

namespace OMA.S_mo_201151

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

/-- A morphism `f : X ⟶ Spec k` makes `X` a `k`-variety in the sense of the source (the convention
of Lazda and Pál): a separated `k`-scheme of finite type, where finite type means locally of finite
type and quasi-compact. -/
def IsVariety {k : Type u} [CommRing k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f

/-- Embeddability in the strong sense of the source: the scheme `X` over the residue field
`k = ResidueField V` admits a locally closed immersion `i`, over `V`, into a smooth proper
`V`-scheme `𝔛`. Here `X` is a `V`-scheme through `Spec k ⟶ Spec V`, the morphism induced by the
residue map `V ⟶ k`. -/
def StronglyEmbeddable (V : Type u) [CommRing V] [IsLocalRing V]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of (ResidueField V))) : Prop :=
  ∃ (𝔛 : Scheme.{u}) (g : 𝔛 ⟶ Spec (CommRingCat.of V)) (i : X ⟶ 𝔛),
    Smooth g ∧ IsProper g ∧ IsImmersion i ∧
    i ≫ g = f ≫ Spec.map (CommRingCat.ofHom (residue V))

/-- There are a complete discrete valuation ring `V` whose fraction field has characteristic zero
and whose residue field `k` is perfect of characteristic `p > 0`, and a `k`-variety `X`
(separated, of finite type) that is not embeddable in the strong sense: `X` admits no locally
closed immersion over `V` into a smooth proper `V`-scheme. -/
theorem main :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : IsAdicComplete (maximalIdeal V) V) (_ : CharZero (FractionRing V))
      (p : ℕ) (_ : p.Prime) (_ : CharP (ResidueField V) p)
      (_ : PerfectField (ResidueField V))
      (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (ResidueField V))),
      IsVariety X f ∧ ¬ StronglyEmbeddable V X f := by
  sorry

end OMA.S_mo_201151

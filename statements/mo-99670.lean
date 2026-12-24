import Mathlib

/-!
# Obstructions to deforming an abelian variety

Source: https://mathoverflow.net/questions/99670
Asked by Akhil Mathew (MathOverflow, 2012-06-15; CC BY-SA). Credit: @happyc0der

## The question

Are abelian varieties unobstructed? That is, given an abelian scheme `X → Spec R` for `R` a
local artinian ring and `Spec R → Spec S` a nilpotent thickening, can we extend `X` to an
abelian scheme over `Spec S`?

The asker adds that the assertion is made somewhat quickly in an article of Katz linked in
the question (N. Katz, Serre-Tate local moduli, in Surfaces algébriques (Orsay 1976-78),
LNM 868, 1981), at the bottom of p. 144, and that Mumford shows in GIT that it is enough to
deform `X` together with its identity section, the abelian structure then following; the
asker does not see how to get that.

The question has no answers. It has six comments. naf (score 5) says that the claim follows
from a theorem of Grothendieck and cites Theorem 2.2.1 of F. Oort, Finite group schemes,
local moduli for abelian varieties, and lifting problems, Compositio Math. 23 (1971).
Jason Starr sketches another route: limit theorems and reduction mod primes to reach a
residue field of characteristic `p`; a general complete intersection curve `C` on the dual
abelian variety such that `X` embeds in the Jacobian `Jac(C)`; since `C` deforms over `S`,
so does `Jac(C)`, and it remains to show that for some deformation of `C` also `X` deforms
as a subvariety of `Jac(C)`. The asker asks why such an embedding exists, Starr answers in
two comments (Picard schemes, Serre vanishing and Serre duality, Bertini's theorem), and the
asker replies that he will have to think more about it.

## What `main` states

`main` asserts the affirmative answer: for every local Artinian ring `R`, every commutative
ring `S` with a surjective ring map `φ : S → R` whose kernel is a nilpotent ideal, and every
abelian scheme `X` over `Spec R`, there is an abelian scheme `Y` over `Spec S` whose base
change `Y ×_{Spec S} Spec R` along `Spec R → Spec S` is isomorphic to `X` as a group scheme
over `Spec R`. A disproof of `main`, that is such `R`, `S`, `φ` and `X` for which no such `Y`
exists, answers no.

## Modelling choices

* `R` and `S` are commutative rings in a common universe `u`, and all schemes live in the
  same universe. `R` is local (`IsLocalRing`) and Artinian (`IsArtinianRing`).
* The nilpotent thickening `Spec R → Spec S` is `Spec` of a ring map `φ : S →+* R` that is
  surjective (so `Spec R → Spec S` is a closed immersion) with nilpotent kernel
  (`IsNilpotent (RingHom.ker φ)`, i.e. `(ker φ) ^ n = 0` for some `n`): equivalently
  `R ≅ S ⧸ I` with `I` a nilpotent ideal (a finite order thickening in the sense of
  Stacks Tag 04EX). Thickenings in the weaker sense, where the ideal is only a nil ideal
  (every element nilpotent), are not included; for Noetherian `S` the two notions agree.
  The passage of Katz the asker refers to (see Background) likewise has a nilpotent ideal
  and no Noetherian hypothesis.
* As in the source, nothing else is assumed about `S`. Such an `S` is automatically a local
  ring whose maximal ideal is nilpotent, hence Artinian exactly when it is Noetherian.
  The case of a surjection of local Artinian rings (the setting of deformation theory over
  Artinian rings, and of the restatement of this problem on Left to Solve) is the special
  case of `main` in which `S` is Noetherian.
* Group schemes over a scheme `T` are group objects of `Over T` for its cartesian monoidal
  structure, given by fibre products over `T` (Mathlib's `Grp (Over T)`); morphisms are
  morphisms of schemes over `T` compatible with the group laws.
* Abelian scheme (Mumford, GIT, Chapter 6): a group scheme over `T` whose structure morphism
  is smooth (`Smooth`) and proper (`IsProper`) with geometrically connected fibres
  (`GeometricallyConnected`: every base change to the spectrum of a field is a connected,
  in particular nonempty, space). The merged statement mo-294552 uses the same three
  conditions over `ℚ`. Commutativity is automatic for abelian schemes (rigidity) and is not
  imposed. The relative dimension is not fixed; the trivial group scheme counts and lifts
  trivially.
* Base change along `Spec R → Spec S` is the functor that pullback along `Spec.map φ` induces
  on group objects (Mathlib's `(Over.pullback _).mapGrp`, as used for
  `Over.grpObjMkPullbackSnd`). The underlying scheme of the image of `Y` is the fibre
  product of `Y` and `Spec R` over `Spec S`, with the base changed group law.
* To extend `X` means: an isomorphism between the base change of `Y` and `X` in
  `Grp (Over (Spec R))`, that is, an isomorphism of group schemes over `Spec R`.

Not stated here: the reduction, attributed by the asker to Mumford, to deforming `X` together
with its identity section.

## Background (not from the source, not checked in Lean)

* The expected answer is yes. For a surjection of local Artinian rings this is Grothendieck's
  theorem that abelian schemes have unobstructed deformations, the theorem naf cites.
  F. Oort, Compositio Math. 23 (1971), Theorem 2.2.1 (Grothendieck), states: for an abelian
  variety `X₀` of dimension `g` over a field `k` and a complete local Noetherian ring `W`
  with residue field `k` (Oort names `W = k` in characteristic 0 and `W = W(k)` in
  characteristic `p` as the interesting cases), the functor of deformations of `X₀` to
  abelian schemes over local Artinian `W`-algebras with residue field `k` is pro-represented
  by `W[[t_{1,1}, ..., t_{g,g}]]`; the proof shows that this functor is formally smooth, that
  is, such deformations lift along every surjection of these algebras. Since a local
  Artinian ring with residue field `k` is an algebra over a Cohen ring of `k` (over `k`
  itself in characteristic 0) compatibly with its residue field (Cohen structure theorem),
  this gives the case of `main` in which `S` is Artinian. Oort defines abelian schemes as
  here (group schemes that are smooth and proper with geometrically connected fibres, citing
  GIT, Definition 6.1). The theorem is also cited from P. Norman and F. Oort, Ann. of Math.
  112 (1980), and L. Illusie, Astérisque 127 (1985); these two citations were not checked.
  C.-L. Chai and F. Oort, Moduli of abelian varieties and p-divisible groups (arXiv
  math/0701479), Corollary 2.9, states that the deformation functor of a `g`-dimensional
  abelian variety over a perfect field `K` of characteristic `p`, on local Artinian
  `W(K)`-algebras, is represented by a smooth formal scheme over `W(K)` of relative
  dimension `g^2`. G. Dospinescu's notes, Lifting abelian schemes: theorems of Serre-Tate and
  Grothendieck, prove it for small extensions of local Artinian rings (Theorem 2.1 there) by
  the route the asker mentions: lift `X` to a smooth proper scheme with a section lifting the
  identity, which then carries an abelian scheme structure lifting that of `X`.
* Non-Noetherian `S`. The passage of Katz the asker refers to is in the proof of Theorem
  1.2.1 (Serre-Tate) of the linked article. Its setting is, in the notation of `main`: `S` a
  ring in which a prime `p` is nilpotent, `I` a nilpotent ideal of `S` and `R = S/I`, with
  no Noetherian, local or Artinian hypothesis. At the bottom of p. 144 Katz asserts that a
  given abelian scheme over `R` lifts to an abelian scheme over `S`, giving as reason only
  that `S` is a nilpotent thickening of `R`, with no proof or reference. If the residue field
  of `R` has characteristic `p > 0`, then `p` is nilpotent in `S` (the maximal ideal of `S`
  is nilpotent), so Katz's assertion covers this case of `main`, including non-Noetherian `S`.
  If the residue field has characteristic 0, then `S` is a `ℚ`-algebra; that non-Noetherian
  case is expected to hold by the form of Grothendieck's theorem for nilpotent thickenings of
  affine schemes, but it was not checked against a published source.
-/

namespace OMA.S_mo_99670

open CategoryTheory AlgebraicGeometry

universe u

/-- Schemes over `Spec R`, with the cartesian monoidal structure given by fibre products
over `Spec R`. -/
abbrev SchemeOver (R : Type u) [CommRing R] := Over (Spec (CommRingCat.of R))

/-- An abelian scheme over `T` (Mumford, GIT, Chapter 6): a group scheme over `T` whose
structure morphism is smooth and proper with geometrically connected fibres. -/
def IsAbelianScheme {T : Scheme.{u}} (A : Grp (Over T)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- Base change of group schemes along `Spec R ⟶ Spec S`, the morphism induced by
`φ : S →+* R`: the underlying scheme of the image of `Y` is the fibre product
`Y ×_{Spec S} Spec R`, with the induced group law. -/
noncomputable abbrev baseChange {R S : Type u} [CommRing R] [CommRing S] (φ : S →+* R) :
    Grp (SchemeOver S) ⥤ Grp (SchemeOver R) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp

/-- Abelian schemes are unobstructed: every abelian scheme over a local Artinian ring `R`
extends, as an abelian scheme, along every nilpotent thickening `Spec R → Spec S`. -/
theorem main :
    ∀ (R S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [IsArtinianRing R]
      (φ : S →+* R), Function.Surjective φ → IsNilpotent (RingHom.ker φ) →
      ∀ X : Grp (SchemeOver R), IsAbelianScheme X →
        ∃ Y : Grp (SchemeOver S), IsAbelianScheme Y ∧
          Nonempty ((baseChange φ).obj Y ≅ X) := by
  sorry

end OMA.S_mo_99670

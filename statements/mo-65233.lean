import Mathlib

/-!
# Lifting varieties from char. p to char. 0 after alterations

Source: https://mathoverflow.net/questions/65233
Asked by shenghao (MathOverflow, 2011-05-17; CC BY-SA). Credit: @happyc0der

## The question

Let X be a projective smooth variety over an algebraically closed field k of characteristic p.
Does there always exist an alteration Y → X, with Y also projective smooth, such that Y lifts to
characteristic 0? The asker adds that alteration is just a try, to be replaced by any reasonable
geometric construction if one wants; for instance, a proper surjection would be fine. The
motivation is a side remark: over k = F̄_p, modulo the Tate conjecture, abelian varieties generate
the motives of all smooth projective varieties, and abelian varieties lift, so the asker wonders
whether liftability of motives can be realized geometrically. The question links the MathOverflow
question Lifting varieties to characteristic zero (questions/25337), which asks for an example of
a smooth proper variety over F_p that is not the special fibre of any smooth proper scheme over
Z_p.

The thread has no answers. In the comments, Karl Schwede recalls that Bhargav Bhatt asked in his
thesis (Remark 5.5.5) whether any variety can be dominated by a smooth one that lifts to W_2(k);
Matt adds that, as Torsten Ekedahl points out, after a sequence of curve contractions and a
deformation even Hirokado's non-liftable Calabi-Yau threefold lifts to characteristic 0. The
asker thanks both and asks where to find Bhatt's thesis, and in a last comment (2011-06-27) says
that the question seems to be still open.

## What `main` states

The negative answer, as the conjunction of two negated universal statements:
1. it is not true that for every prime p, every algebraically closed field k of characteristic p
   and every smooth projective variety X over k there are a smooth projective variety Y over k
   and an alteration π : Y → X over k such that Y lifts to characteristic 0;
2. the same with alteration replaced by proper surjective morphism, the fallback the asker
   explicitly accepts.

Every alteration is a proper surjection, so the second statement implies the first (checked in a
scratch file); the first is kept because it is the question as asked. A proof of `main` answers
the question no, in both forms. A disproof of `main` shows that the answer is yes at least for
proper surjections, which the asker says would be fine.

## Modelling choices

* p is a prime and k : Type is a field with `IsAlgClosed k` and `CharP k p`. Schemes live in
  `Scheme.{0}`; a scheme over k is a scheme X with a morphism f : X ⟶ Spec k.
* A smooth projective variety over k (`IsSmoothProjectiveVariety`) is an integral scheme X whose
  structure map f is smooth (`Smooth`, of any relative dimension) and projective in the sense of
  `ProjectiveOver`: f factors through a closed immersion into projective space
  Proj k[x_0, ..., x_m] over Spec k (the definition of the merged statement mo-130575). As k is
  algebraically closed, integral is the same as geometrically integral, and projective schemes
  are separated and of finite type, so this is the usual notion.
* Y comes with its structure map g, and π : Y ⟶ X is a morphism over k: π ≫ f = g.
* An alteration (de Jong, Smoothness, semi-stability and alterations, 1996) is a dominant proper
  morphism from an integral scheme that is finite over some nonempty open subset of the target.
  For a proper morphism dominant is the same as surjective (the image is closed and dense), so
  `IsAlteration π` asks that π be proper (`IsProper`) and surjective (`Surjective`) and that the
  restriction π ∣_ U of π over some nonempty open U of X be finite (`IsFinite`). The integrality
  of Y is part of `IsSmoothProjectiveVariety k g`. Since X is integral, nonempty opens are dense.
* In the second statement the alteration is replaced by `IsProper π` and `Surjective π`. Here
  properness is automatic (Y is proper over k and X is separated over k), and it is kept to match
  the wording a proper surjection.
* Lifting (`LiftsToCharZero`) follows the definition of the paper that settles the question (see
  Status): a discrete valuation ring R of characteristic 0 with residue field k and a flat proper
  R-scheme whose special fibre is isomorphic to Y. In Lean: R : Type with `IsDomain`,
  `IsDiscreteValuationRing` and `CharZero`; a surjective ring map φ : R →+* k (its kernel is the
  maximal ideal of R, so φ identifies the residue field of R with k); a scheme 𝒴 with a flat proper
  morphism h : 𝒴 ⟶ Spec R; and an isomorphism e from the special fibre, the fibre product of h and
  Spec φ, to Y over k, that is, compatible with the projections to Spec k.
* For the negative answer the weakest notion of lift gives the strongest statement, and the
  choices above are the weakest usual ones. Asking R to be complete changes nothing: base change
  to the completion keeps flatness, properness and the special fibre. Asking the lift to be smooth
  changes nothing either, since a flat proper lift of a smooth Y is smooth: the non-smooth locus
  is closed and misses the special fibre, and a closed subset of a proper R-scheme that misses the
  special fibre is empty. Asking for a projective lift (as the site restatement does) or for a
  lift over the Witt vectors W(k) only makes lifting harder, so `main` implies those versions.
  Letting the residue field grow would not change the answer either: the cited Theorem 6.3 also
  rules out lifts of the base change of Y to any field extension of k. Formal lifts and lifts over
  W_2(k) are weaker notions; Remark 6.6 of the paper says that its methods do not settle the
  question for them (for W_2(k) this is Bhatt's question), and `main` does not address them.
* R : Type and 𝒴 : Scheme.{0} lose nothing: a discrete valuation ring embeds in its completion,
  so one with residue field k has cardinality at most that of the sequences in k, and 𝒴 is of
  finite type over R.
* As negated universal statements, the two parts of `main` assert that a counterexample exists for
  some p and some k. The construction cited below gives one for every prime p and every
  algebraically closed field k of characteristic p.

## Status

Answered no in the literature: R. van Dobben de Bruyn, A variety that cannot be dominated by one
that lifts, Duke Math. J. 170 (2021), 1251-1289, arXiv:1902.07885. Its Question 1, called a
well-known open problem there, asks for a smooth proper variety X over F̄_p whether there are a
smooth proper variety Y and a surjection Y → X such that Y lifts to characteristic 0, and the paper
answers it negatively. Construction 6.1 takes any prime p, any algebraically closed field k of
characteristic p, a supersingular curve C over k of genus at least 2, and a suitable smooth stably
irreducible divisor X in C^3; stably irreducible divisors are irreducible (Definition 5.1), so X
is an integral smooth projective surface over k. Theorem 6.3 shows that no smooth proper k-variety
Y (separated, of finite type and geometrically integral) with a dominant rational map Y ⇢ X lifts
to characteristic 0 in the sense above. Every Y in either part of `main` is such a variety (it is
integral, hence geometrically integral as k is algebraically closed, and smooth and projective
over k, with a surjective, hence dominant, morphism to X over k), so this X is a counterexample to
both universal statements. Earlier, Deligne had answered Question 1 negatively when the extension
of function fields K(X) ⊆ K(Y) is required to be purely inseparable (as recalled in the paper).

## Checks (in scratch files)

* Spec k is a smooth projective variety over k for every field k: the inclusion of the point
  x_0 = 1 of the chart D₊(x_0) of Proj k[x_0] is a closed immersion over Spec k, because that chart
  is all of Proj k[x_0]. So the hypotheses of `main` can hold (p = 2, k an algebraic closure of
  F_2, X = Spec k).
* Spec k lifts over W(k), a discrete valuation ring of characteristic 0 whose zeroth coordinate
  map onto k is surjective, and every isomorphism onto a nonempty scheme is an alteration. Hence
  for X = Spec k the conclusions of both parts hold with Y = X and π the identity: the trivial
  variety is not a counterexample.
* The second part of `main` implies the first.
* decide, simp, trivial, tauto, norm_num, omega, rfl, aesop and exact? fail on `main`, and simp
  and decide fail on its negation.
-/

namespace OMA.S_mo_65233

open AlgebraicGeometry CategoryTheory Limits

/-- The morphism `a : X ⟶ Spec A` factors through a closed immersion into projective space
`Proj A[x_0, ..., x_m]` over `Spec A` (as in the merged statement mo-130575). -/
def ProjectiveOver {A : Type} [CommRing A] {X : Scheme.{0}}
    (a : X ⟶ Spec (CommRingCat.of A)) : Prop :=
  ∃ (m : ℕ),
    letI := MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := A)
    let P := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A
    ∃ i : X ⟶ Proj P, IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero P ≫ Spec.map (CommRingCat.ofHom (algebraMap A (P 0))) = a

/-- `X`, with structure map `f`, is a smooth projective variety over the field `k`: `X` is
integral and `f` is smooth and projective. -/
def IsSmoothProjectiveVariety (k : Type) [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ Smooth f ∧ ProjectiveOver f

/-- `π` is an alteration onto its target (the integrality of the source is required
separately): `π` is proper and surjective, and finite over some nonempty open subset of the
target. -/
def IsAlteration {Y X : Scheme.{0}} (π : Y ⟶ X) : Prop :=
  IsProper π ∧ Surjective π ∧ ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsFinite (π ∣_ U)

/-- `Y`, with structure map `g`, lifts to characteristic zero: there are a discrete valuation
ring `R` of characteristic zero, a surjective ring map `φ : R →+* k` (identifying the residue
field of `R` with `k`), a flat proper morphism `h : 𝒴 ⟶ Spec R` and an isomorphism over `k`
from the special fibre of `h` (its base change along `Spec φ`) to `Y`. -/
def LiftsToCharZero (k : Type) [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : CharZero R) (φ : R →+* k), Function.Surjective φ ∧
    ∃ (𝒴 : Scheme.{0}) (h : 𝒴 ⟶ Spec (CommRingCat.of R)), Flat h ∧ IsProper h ∧
      ∃ e : pullback h (Spec.map (CommRingCat.ofHom φ)) ≅ Y,
        e.hom ≫ g = pullback.snd h (Spec.map (CommRingCat.ofHom φ))

/-- The negative answer: (1) not every smooth projective variety `X` over an algebraically
closed field `k` of characteristic `p > 0` admits an alteration `π : Y ⟶ X` over `k` from a
smooth projective variety `Y` over `k` that lifts to characteristic zero; (2) the same with
alteration replaced by proper surjective morphism. -/
theorem main :
    (¬ ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
        (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), IsSmoothProjectiveVariety k f →
        ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ X),
          π ≫ f = g ∧ IsSmoothProjectiveVariety k g ∧ IsAlteration π ∧
          LiftsToCharZero k g) ∧
    (¬ ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
        (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), IsSmoothProjectiveVariety k f →
        ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ X),
          π ≫ f = g ∧ IsSmoothProjectiveVariety k g ∧ IsProper π ∧ Surjective π ∧
          LiftsToCharZero k g) := by
  sorry

end OMA.S_mo_65233

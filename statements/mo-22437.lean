import Mathlib

/-!
# A variety always has a compactification. Is there an easy proof?

Source: https://mathoverflow.net/questions/22437 (asked by Qfwfq on 24 April 2010, CC BY-SA)
Credit: @happyc0der

## The source

The question, quoted (the TeX dollar signs are dropped):

  This is of course a special case of the more difficult question on compactifiable
  morphisms. I would like to know if there is an easier proof of the following fact:
  Every algebraic variety X admits an open embedding into a proper variety.
  It may be just an easy homework exercise, but I'm not sure how to proceed.

The question has no answers. In the comments, Charles Staats recalls the definition of a
variety as a separated reduced scheme of finite type over a field (some authors, among them
Mumford and Hartshorne, also ask for the scheme to be integral and the field to be
algebraically closed). The asker replies that one may assume irreducibility, which for
varieties is the same as integrality, and that the base field is the complex numbers.
Mariano Suárez-Álvarez and the asker note that the quasi-projective case is easy: take the
closure in a projective embedding. Brian Conrad comments that even this special case of the
compactification theorem is deep, that Nagata wrote an entire paper on the case over a field,
and that working over the complex numbers does not make the proof simpler.

## What `main` asserts

Whether an easier proof exists cannot be expressed as a Lean proposition, so `main` states
the fact itself: for every field k, every integral scheme X that is separated and of finite
type over k admits an open immersion over k into an integral scheme Y that is proper over k.

This is a known theorem, Nagata's compactification theorem: M. Nagata, Imbedding of an
abstract variety in a complete variety, J. Math. Kyoto Univ. 2 (1962), 1-10. Proofs of more
general versions are due to Nagata (J. Math. Kyoto Univ. 3 (1963)), Deligne (written up by
B. Conrad, J. Ramanujan Math. Soc. 22 (2007)), Lütkebohmert (Manuscripta Math. 80 (1993)) and
Temkin (Israel J. Math. 185 (2011)). If a general version gives a proper k-scheme that is not
integral, replacing it by the closure of the image of X, with its reduced structure, gives the
integral Y of `main`. So `main` is expected to be true, and no disproof is expected. Mathlib
does not contain it.

## Modelling choices

* Variety: Stacks Project Definition 020D. `IsVariety s` says that X is integral and that its
  structure morphism s is separated and of finite type (locally of finite type and
  quasi-compact). This is the predicate of the merged statement `OMA.S_mo_78436`.
* Field: an arbitrary field k, of any characteristic and not necessarily algebraically
  closed, because the question fixes none. The case of the complex numbers, which the asker
  allows, is a special case.
* Integrality of X is allowed by the asker's comment. The version for reduced but possibly
  reducible varieties, which also follows from Nagata's theorem, is not stated.
* Proper variety: a variety Y over the same field whose structure morphism t is proper
  (Mathlib's `IsProper`: separated, universally closed and locally of finite type).
* Open embedding: Mathlib's `IsOpenImmersion`, for a morphism j over k, that is j ≫ t = s.
* No density clause: the question asks for none, and density holds anyway. Y is integral,
  hence irreducible, and X is nonempty (integral schemes are nonempty in Mathlib), so the
  open image of j is a nonempty open subset of an irreducible space, which is dense.
* Universes: k and the schemes live in one universe u, the universe of Spec k.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace OMA.S_mo_22437

/-- The morphism `s : X ⟶ S` is the structure morphism of a variety in the sense of Stacks
Project Definition 020D (with `S = Spec k` for a field `k`): the scheme `X` is integral and
`s` is separated and of finite type, that is locally of finite type and quasi-compact. -/
def IsVariety {S X : Scheme.{u}} (s : X ⟶ S) : Prop :=
  IsIntegral X ∧ IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s

/-- Every variety `X` over a field `k` admits an open immersion `j`, over `k`, into a
variety `Y` that is proper over `k` (Nagata's compactification theorem over a field). -/
theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (s : X ⟶ Spec (.of k)), IsVariety s →
      ∃ (Y : Scheme.{u}) (t : Y ⟶ Spec (.of k)) (j : X ⟶ Y),
        IsVariety t ∧ IsProper t ∧ IsOpenImmersion j ∧ j ≫ t = s := by
  sorry

end OMA.S_mo_22437

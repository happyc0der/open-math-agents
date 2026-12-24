import Mathlib

/-!
# Existence of a family of elliptic curves with large torsion subgroup

Source: https://mathoverflow.net/questions/177494 (asked by Allan MacLeod, 31 July 2014)
Credit: @happyc0der

## The question

The asker cites two pages of Andrej Dujella, High rank elliptic curves with prescribed torsion
and Infinite families of elliptic curves with high rank and prescribed torsion, the second one
being about families. Quoted (TeX dropped):

  There are no known families with torsion Z/9Z, Z/10Z, Z/12Z, and Z/2Z × Z/8Z.
  I have already spent a reasonable amount of time hunting for such a beast. To save me wasting
  my time, I would like to ask experts whether they would expect such a family to exist, and if
  so, why? Alternatively, if they do not expect such a family to exist, could they also give a
  plausible reason?

Dujella's families page says: Let T be an admissible torsion group for an elliptic curve over
the rationals. Define

  G(T) = sup {rank E(Q(t)) : E is an elliptic curve over Q(t) with nonconstant j-invariant
  and torsion group T},

and it tabulates the best known lower bounds for G(T). A family in the question is such a curve
E of positive rank, that is, the question is whether G(T) ≥ 1:
* Curves over Q(t) of rank 0 with each of these torsion groups exist: when the question was
  asked, the page listed the bound G(T) ≥ 0 for all four groups, credited to Kubert (1976), whose
  parametrizations give such curves. A first comment (Felipe Voloch) recalls that such families
  exist because the modular curves involved have genus 0, and S. Carnahan finds that reading
  consistent with the zero entries of the page; Vesselin Dimitrov replies that these rank 0
  curves over Q(t) are already cited in Dujella's table, so he suspects the question is more
  subtle. The asker's remark that he has spent time hunting for such a family also fits only
  the positive rank reading.
* In the comments user duje (Andrej Dujella) points to the earlier question
  https://mathoverflow.net/questions/89645, which indicates that for these four torsion groups
  there are no examples of elliptic curves over Q(t) with rank ≥ 1. That question describes the
  missing objects as parametric families of elliptic curves over Q(t) with these groups as the
  torsion subgroup and rank at least 1.
* Infinitely many curves over Q with these torsion groups and positive rank were already known
  (the page's second table, for C(T) = lim sup of rank E(Q) over curves E over Q with torsion
  group T, cites Suyama 1985 and Atkin and Morain 1993 for C(T) ≥ 1).
* One answer points out that Atkin and Morain (Math. Comp. 60 (1993)) give families of rank at
  least 1 with torsion Z/2Z × Z/8Z, Z/9Z and Z/10Z, but that these are parametrized by points of
  an elliptic curve and are not 1-parameter families, i.e. curves over Q(T).
* An early comment (Dimitrov) first read the question as asking for families whose rank equals
  the record rank over Q. We do not use that reading: the asker singles out exactly the four
  groups for which the page's bound for G(T) was 0, and Dujella's comment and the Atkin and
  Morain answer speak of rank ≥ 1.

## Modelling choices

* Q(t) is `RatFunc ℚ`. An elliptic curve over Q(t) is a Weierstrass curve with coefficients
  a₁, a₂, a₃, a₄, a₆ in Q(t) and unit (that is, nonzero) discriminant, `E.IsElliptic`. Every
  elliptic curve over a field has such a model. Its group E(Q(t)) is `E.Point` (the point at
  infinity and the affine points, with Mathlib's chord-tangent group law; Mathlib builds this
  group with decidable equality on the field, supplied classically).
* Nonconstant j-invariant: Mathlib's `E.j` (that is, c₄³ / Δ, an isomorphism invariant) is not
  a constant, i.e. not the image of a rational number.
* Torsion group T: the torsion subgroup `AddCommGroup.torsion E.Point` of E(Q(t)) is isomorphic
  to T, as in Dujella's definition. These four groups are maximal in Mazur's list, and E(Q(t))
  has torsion on that list (specialization at a parameter of good reduction is injective on
  torsion), so asking only for a subgroup isomorphic to T would give the same truth value.
* rank E(Q(t)) ≥ 1 is `1 ≤ Module.rank ℤ E.Point`, which says that some point of E(Q(t)) has
  infinite order.
* Z/2Z × Z/8Z is `ZMod 2 × ZMod 8`.
* The nonconstant-j condition is essential. A curve E over Q, viewed over Q(t), has
  E(Q(t)) = E(Q) (a rational map from the projective line to a curve of genus 1 is constant),
  so without the condition the curves over Q of positive rank just mentioned would prove the
  statement.

## Direction and status

`main` asserts the positive answer for all four torsion groups: for each T among Z/9Z, Z/10Z,
Z/12Z and Z/2Z × Z/8Z there is an elliptic curve over Q(t) with nonconstant j-invariant,
torsion subgroup isomorphic to T and positive rank (Dujella's G(T) ≥ 1). A disproof of `main`
shows that for at least one of the four groups every such curve over Q(t) has rank 0.
The thread does not settle the question. Besides the Atkin and Morain remark above, the other
answer suggests that these torsion groups are the least dense ones, citing Table 1 of a preprint
on Andrew Snowden's web page that counts elliptic curves with prescribed torsion. Dujella's
families page, as read on 24 December 2026, lists G(Z/9Z) ≥ 1 and G(Z/2Z × Z/8Z) ≥ 1, credited to
J. Badesa (personal communication, 2026), and still only G(Z/10Z) ≥ 0 and G(Z/12Z) ≥ 0
(Kubert 1976).
-/

namespace OMA.S_mo_177494

open scoped Classical in
/-- Dujella's G(T) ≥ 1 for an abelian group `T`: there is an elliptic curve `E` over
`ℚ(t)` whose `j`-invariant is not constant, whose group of `ℚ(t)`-points `E(ℚ(t))` has torsion
subgroup isomorphic to `T`, and whose Mordell-Weil rank over `ℚ(t)` is at least 1. -/
def ExistsPositiveRankFamily (T : Type) [AddCommGroup T] : Prop :=
  ∃ (E : WeierstrassCurve.Affine (RatFunc ℚ)) (_ : E.IsElliptic),
    (∀ c : ℚ, E.j ≠ algebraMap ℚ (RatFunc ℚ) c) ∧
    Nonempty (AddCommGroup.torsion E.Point ≃+ T) ∧
    1 ≤ Module.rank ℤ E.Point

/-- There are elliptic curves over `ℚ(t)` with nonconstant `j`-invariant and positive rank
whose torsion subgroup is `ℤ/9ℤ`, `ℤ/10ℤ`, `ℤ/12ℤ`, resp. `ℤ/2ℤ × ℤ/8ℤ`. -/
theorem main :
    ExistsPositiveRankFamily (ZMod 9) ∧ ExistsPositiveRankFamily (ZMod 10) ∧
      ExistsPositiveRankFamily (ZMod 12) ∧ ExistsPositiveRankFamily (ZMod 2 × ZMod 8) := by
  sorry

end OMA.S_mo_177494

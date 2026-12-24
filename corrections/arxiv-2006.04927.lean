import Mathlib

/-!
# Oort's conjecture: amalgamation of Newton polygons of curves

Joe Kramer-Miller, *Some unlikely intersections between the Torelli locus and Newton strata
in 𝒜_g*, Conjecture 1.1 (Oort; Cornelissen and Oort, Problems from the workshop on automorphisms
of curves, Conjecture 8.5.7).
https://arxiv.org/abs/2006.04927

Claim: let C and C' be smooth projective curves in characteristic p, of genera g and g', with
Newton polygons P and P'. Then there is a smooth projective curve C'' of genus g + g' whose
Newton polygon is the amalgamation of P and P': its slopes are the disjoint union of the slopes
of P and of P'.

Modelling choices.
* A curve over a finite field k is a scheme X with a structure morphism to Spec k that is smooth
  of relative dimension one, proper and geometrically connected (`IsCurve`). Such an X is a
  smooth projective geometrically integral curve, and every such curve is of this form.
* Newton polygons through Frobenius. The Newton polygon of a curve is that of the p-divisible
  group of its Jacobian. As the paper recalls in Section 2.3, for a curve over F_q it is the
  q-adic Newton polygon of the numerator ∏ (1 - α_i T) of the zeta function, so its slopes are
  the q-adic valuations of the α_i. We take the α_i in the algebraic closure `PadicAlgCl p` of
  Q_p: they are nonzero and #X(L) = #L + 1 - Σ α_i ^ [L : k] for every finite extension L of k,
  where X(L) is the set of morphisms Spec L ⟶ X over Spec k (`Points`, `IsNewtonPolygon`).
  Weil's theorem gives such α, and Newton's identities in characteristic zero show that these
  conditions determine the multiset α, hence the multiset of slopes log ‖α_i‖ / log ‖q‖ with
  q = #k (`qadicVal`), which lie in [0, 1].
* Curves over finite fields suffice. The Newton polygon does not change under extension of the
  base field. A curve over F̄_p comes by base change from a curve over a finite field, and the
  Newton polygons of curves of genus g over an algebraically closed field of characteristic p do
  not depend on that field, since the Newton strata of the moduli space of curves are defined
  over F_p. So the statement below, for curves over arbitrary finite fields of characteristic p,
  is equivalent to the conjecture over any algebraically closed field of characteristic p.
* Genus. A curve of genus g has 2g slopes, so a curve whose slopes are ν₁ + ν₂ has genus
  g₁ + g₂; the genus is therefore not stated separately.
* The prime. The paper assumes p odd throughout; the site poses the conjecture, as Oort did, for
  every prime p, and main follows the site.

Correction: main used to state the lattice-point estimate from the proof of Lemma 2.14 (the
number of (x, y) in {0, ..., g}² with 2y < x - a g grows quadratically in g), an elementary
counting fact that mentions no curve, Newton polygon or characteristic p, so a proof of it
settled nothing about the conjecture the site poses. main now states Oort's amalgamation
conjecture, Conjecture 1.1 of the paper, and the definition latticeCount, used only by the old
main, is removed.
-/

namespace OMA.S_arxiv_2006_04927

open CategoryTheory AlgebraicGeometry

/-- A curve over the field k: a scheme X whose structure morphism s to Spec k is smooth of
relative dimension one, proper and geometrically connected. -/
def IsCurve {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) : Prop :=
  SmoothOfRelativeDimension 1 s ∧ IsProper s ∧ GeometricallyConnected s

/-- The L-points of X over k: the morphisms Spec L ⟶ X over Spec k. -/
def Points {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) (L : Type) [Field L]
    [Algebra k L] : Type :=
  {x : Spec (.of L) ⟶ X // x ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k L))}

/-- The q-adic valuation of a in the algebraic closure of Q_p, for the p-adic norm, normalized
so that q has valuation one. -/
noncomputable def qadicVal (p : ℕ) [Fact p.Prime] (q : ℕ) (a : PadicAlgCl p) : ℝ :=
  Real.log ‖a‖ / Real.log ‖(q : PadicAlgCl p)‖

/-- ν is the Newton polygon of the curve s over the finite field k, as its multiset of slopes:
the q-adic valuations (q = #k) of the reciprocal roots α of the numerator of the zeta function,
which are the nonzero α with #X(L) = #L + 1 - Σ α ^ [L : k] for every finite extension L of k. -/
def IsNewtonPolygon (p : ℕ) [Fact p.Prime] {k : Type} [Field k] {X : Scheme.{0}}
    (s : X ⟶ Spec (.of k)) (ν : Multiset ℝ) : Prop :=
  ∃ α : Multiset (PadicAlgCl p), (0 : PadicAlgCl p) ∉ α ∧
    (∀ (L : Type) [Field L] [Algebra k L] [Finite L],
      (Nat.card (Points s L) : PadicAlgCl p) =
        (Nat.card L : PadicAlgCl p) + 1 - (α.map (· ^ Module.finrank k L)).sum) ∧
    ν = α.map (qadicVal p (Nat.card k))

/-- Oort's conjecture, Conjecture 1.1 of the paper, as posed on the site: for every prime p and
curves X₁ over k₁ and X₂ over k₂, finite fields of characteristic p, with Newton polygons ν₁
and ν₂ (multisets of slopes), there is a curve X over a finite field of characteristic p whose
Newton polygon is the amalgamation ν₁ + ν₂; its genus is then the sum of the two genera. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (k₁ : Type) [Field k₁] [Finite k₁] [CharP k₁ p] (X₁ : Scheme.{0}) (s₁ : X₁ ⟶ Spec (.of k₁))
    (k₂ : Type) [Field k₂] [Finite k₂] [CharP k₂ p] (X₂ : Scheme.{0}) (s₂ : X₂ ⟶ Spec (.of k₂))
    (ν₁ ν₂ : Multiset ℝ),
    IsCurve s₁ → IsCurve s₂ → IsNewtonPolygon p s₁ ν₁ → IsNewtonPolygon p s₂ ν₂ →
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p) (X : Scheme.{0})
      (s : X ⟶ Spec (.of k)), IsCurve s ∧ IsNewtonPolygon p s (ν₁ + ν₂) := by
  sorry

end OMA.S_arxiv_2006_04927

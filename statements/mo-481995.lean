import Mathlib

/-!
# Lifting smooth proper varieties over finite fields to finite extensions of W(k)[1/p]

Source: https://mathoverflow.net/questions/481995
Asked by user145752 (MathOverflow, 2024-11-08; CC BY-SA). Credit: @happyc0der

## The question

Let k be a finite field of characteristic p > 0 and X a smooth proper variety over k. The asker
recalls that it is generally unknown whether X admits a smooth proper lifting over W(k), and
asks, for a finite extension K of W(k)[1/p] with ring of integers O_K and residue field κ(O_K):

1. For a given X, does there necessarily exist such a K and a smooth proper variety X̃ over O_K
   such that X ⊗_k κ(O_K) ≃ X̃ ⊗_{O_K} κ(O_K)?
2. Additionally, if such a K exists, would this extension necessarily be unramified?

The question has no answers on MathOverflow.

## What `main` states

`main` is the conjunction of the negative answers to both questions: (1) not every smooth
proper variety X over a finite field k lifts, in the above sense, over O_K for some finite
extension K of W(k)[1/p] (`HasLift`); (2) not every such X that lifts over O_K for some K also
lifts over O_K for some unramified K (`HasUnramifiedLift`). A proof of `main` answers both
questions no; a disproof shows that at least one of the answers is yes.

## Modelling choices

* k is a finite field of characteristic p, p prime; `main` quantifies over all such p and k.
* A smooth proper variety over k is a scheme X with a morphism f : X ⟶ Spec k that is
  geometrically integral, smooth and proper. Geometric integrality is the stricter reading of
  variety (it implies that X is integral). As `main` asserts that varieties with certain
  properties exist, the stricter reading makes `main` stronger: a proof of `main` also answers
  the question under the reading integral separated scheme of finite type.
* W(k) is `WittVector p k`. As k is perfect, W(k) is a discrete valuation ring with uniformizer
  p, so W(k)[1/p] is its fraction field, `FractionRing (WittVector p k)`.
* A finite extension K of W(k)[1/p] is a field K that is a finite-dimensional algebra over
  `FractionRing (WittVector p k)`, together with the compatible W(k)-algebra structure
  (`IsScalarTower`), which is used to form O_K.
* O_K is the integral closure of W(k) in K (`Integers`). This is the valuation ring of K, a
  complete discrete valuation ring; in particular it is local. κ(O_K) is O_K ⧸ m for a maximal
  ideal m of O_K. The definitions quantify over m existentially, which is harmless as m is
  unique.
* κ(O_K) is a k-algebra through k = W(k) ⧸ p ⟶ O_K ⧸ m: the map φ : k ⟶ O_K ⧸ m must satisfy
  φ ∘ c = (W(k) ⟶ O_K ⟶ O_K ⧸ m), where c : W(k) ⟶ k is the zeroth Witt coordinate
  (`WittVector.constantCoeff`, surjective with kernel p W(k)). This condition determines φ.
* X̃ is a scheme Y with a smooth proper morphism g : Y ⟶ Spec O_K, as in the usual notion of a
  smooth proper lifting. Y is not also required to be integral: for geometrically integral X
  every such Y is integral anyway. Indeed Y is regular, and it is connected: each connected
  component of Y is proper over the local ring O_K, so its image contains the closed point and
  it meets the special fibre, which is isomorphic to X ⊗_k κ(O_K) and hence connected.
* The isomorphism X ⊗_k κ(O_K) ≃ X̃ ⊗_{O_K} κ(O_K) is an isomorphism of κ(O_K)-schemes: an
  isomorphism of the two fibre products that commutes with their projections to Spec κ(O_K).
* Question 2 read literally (must every K that works be unramified?) has a trivial negative
  answer: a lift over O_K base changes to a lift over O_L for every finite extension L of K,
  and L can be taken ramified. We state the intended reading: if some K works for X, does some
  unramified K work too? K is unramified over W(k)[1/p] when its ramification index is 1, that
  is, when p generates the maximal ideal of O_K (`IsUnramified`: the ideal p O_K is maximal).
  The residue field may still grow: for unramified K, O_K is W(κ) for a finite extension κ of k.
* Schemes are in `Scheme.{0}` and K is in `Type`.

## Background (not from the source, not checked in Lean)

Both questions have negative answers in the literature, which is why `main` asserts them.
1. Serre (Proc. Natl. Acad. Sci. USA 47 (1961), 108–109) gave the first smooth projective
   varieties in characteristic p that do not lift to characteristic zero. Achinger and
   Zdanowicz (Some elementary examples of non-liftable varieties, Proc. Amer. Math. Soc. 145
   (2017); arXiv:1606.04027, Theorem 3.1) show that the blow-up of P³ in all F_p-rational
   points, followed by the blow-up of the strict transforms of all lines through two of them,
   admits over an algebraically closed field no lift to any ring A with pA ≠ 0. This smooth
   projective rational threefold is defined over F_p. Base change of a lift over O_K to the
   completion of the maximal unramified extension of K would be such a lift, so this threefold
   over k = F_p answers question 1 negatively.
2. Lang (Examples of liftings of surfaces and a problem in de Rham cohomology, Compositio Math.
   97 (1995), 157–160, Section 1.3) gives a hyperelliptic surface X₀ over F₃ that lifts to a
   smooth projective scheme over the ring of integers of Q₃(ω), ω a primitive cube root of unity
   (ramification index 2, residue field F₃), and whose Hodge–de Rham spectral sequence does not
   degenerate. By Deligne–Illusie (dimension 2 < 3), X₀ ⊗ κ does not lift to W₂(κ) for any
   finite extension κ of F₃, so X₀ lifts over no unramified O_K.
-/

namespace OMA.S_mo_481995

open AlgebraicGeometry CategoryTheory Limits

/-- The ring of integers `O_K` of `K`: the integral closure of `W(k)` in `K`. -/
noncomputable abbrev Integers (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (K : Type) [Field K]
    [Algebra (WittVector p k) K] : Subalgebra (WittVector p k) K :=
  integralClosure (WittVector p k) K

/-- `X ⊗_k κ ≃ X̃ ⊗_{O_K} κ` as `κ`-schemes for some smooth proper `O_K`-scheme `X̃ = Y`, where
`κ = O_K ⧸ m` for a maximal ideal `m` of `O_K` (the only one, `O_K` being local), and `κ` is a
`k`-algebra through `φ`, the map induced by `W(k) ⟶ O_K ⟶ κ` on `k = W(k) ⧸ p`. -/
def LiftsOver (p : ℕ) [Fact p.Prime] (k : Type) [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (K : Type) [Field K] [Algebra (WittVector p k) K] : Prop :=
  ∃ (m : Ideal (Integers p k K)) (φ : k →+* Integers p k K ⧸ m),
    m.IsMaximal ∧
    φ.comp WittVector.constantCoeff =
      (Ideal.Quotient.mk m).comp (algebraMap (WittVector p k) (Integers p k K)) ∧
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (Integers p k K))),
      Smooth g ∧ IsProper g ∧
      ∃ e : pullback f (Spec.map (CommRingCat.ofHom φ)) ≅
          pullback g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _

/-- `K` is unramified over `W(k)[1/p]`: `p` generates a maximal ideal of `O_K`, so the
ramification index is 1. -/
def IsUnramified (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (K : Type) [Field K]
    [Algebra (WittVector p k) K] : Prop :=
  (Ideal.span {(p : Integers p k K)}).IsMaximal

/-- `X` lifts, in the sense of `LiftsOver`, over `O_K` for some finite extension `K` of
`W(k)[1/p] = FractionRing (WittVector p k)`. -/
def HasLift (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra (WittVector p k) K)
    (_ : Algebra (FractionRing (WittVector p k)) K)
    (_ : IsScalarTower (WittVector p k) (FractionRing (WittVector p k)) K)
    (_ : FiniteDimensional (FractionRing (WittVector p k)) K),
    LiftsOver p k f K

/-- `X` lifts over `O_K` for some finite unramified extension `K` of `W(k)[1/p]`. -/
def HasUnramifiedLift (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra (WittVector p k) K)
    (_ : Algebra (FractionRing (WittVector p k)) K)
    (_ : IsScalarTower (WittVector p k) (FractionRing (WittVector p k)) K)
    (_ : FiniteDimensional (FractionRing (WittVector p k)) K),
    IsUnramified p k K ∧ LiftsOver p k f K

/-- Both questions have negative answers: (1) some smooth proper variety over a finite field
has no lift over the ring of integers of any finite extension of `W(k)[1/p]`, and (2) some smooth
proper variety over a finite field has such a lift but none over an unramified extension. -/
theorem main :
    (¬ ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
        (X : Scheme.{0}) (f : X ⟶ Spec (.of k)),
        GeometricallyIntegral f → Smooth f → IsProper f → HasLift p k f) ∧
    (¬ ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
        (X : Scheme.{0}) (f : X ⟶ Spec (.of k)),
        GeometricallyIntegral f → Smooth f → IsProper f → HasLift p k f →
        HasUnramifiedLift p k f) := by
  sorry

end OMA.S_mo_481995

import Mathlib

/-!
# Supersingular abelian varieties over 𝔽_p with an action of O_E, E imaginary quadratic ramified at p

Source: https://mathoverflow.net/questions/473833
Asked by Suzet (MathOverflow, 2024-06-25). Credit: @happyc0der

## The question

Let `E/ℚ` be a quadratic totally imaginary number field with ring of integers `O_E`, and let
`p > 2` be an odd prime which ramifies in `O_E`, so that `p O_E = 𝔓²`. Assume that
`E_𝔓 ≃ ℚ_p(√(εp))` where `-ε ∈ ℤ_p^×` is not a square. In other words, `E ≃ ℚ(√-δ)` for some
squarefree positive integer `δ` such that `p ∣ δ` and `δ/p` is not a square in `ℤ_p^×`.

Is there a supersingular abelian variety `A` over `𝔽_p` with a non-trivial `O_E`-action, that is,
equipped with an injective map `ι_A : O_E ⊗ ℤ_(p) ↪ End_{𝔽_p}(A) ⊗ ℤ_(p)`? If so, may we require
`A` to be superspecial as well?

The asker's definitions: an abelian variety `A` of dimension `g` over a field `k` of characteristic
`p` is supersingular (resp. superspecial) if, for some (or for all) algebraically closed field
`K ⊇ k`, the base change `A ⊗_k K` is isogenous (resp. isomorphic) to `𝓔^g` for some
supersingular elliptic curve `𝓔` over `K`; an elliptic curve `𝓔` is supersingular if
`𝓔[p](K) = 0`.

The asker notes that `A` cannot be an elliptic curve: for a supersingular elliptic curve `𝓔` over
`𝔽_p`, `End_{𝔽_p}(𝓔) ⊗ ℚ = ℚ(√-p)`, and `ℤ_p[√(εp)]` does not embed into `ℤ_p[√-p]`. After
base change to `𝔽_{p²}` such an action does exist.

## Status

There are no answers. One comment (Pol van Hoften, 2024-09-22, score 1): for any supersingular
abelian variety `A` over `𝔽_p`, take `B = A ⊗_ℤ O_E`; equivalently, a `ℤ`-basis of `O_E` gives an
injective ring map `O_E → M₂(ℤ)`, and `O_E` acts on `A × A` through the natural action of `M₂(ℤ)`.
This answers part 1 positively. The comment does not discuss superspecial varieties, but applied
to a supersingular elliptic curve `A` over `𝔽_p` (one exists for every prime `p`, a standard fact
not taken from the source) the same construction gives a superspecial `A × A`, so part 2 is also
expected to have a positive answer. No proof of this has been written in Lean.

## What `main` states

`main` asserts the positive answer to both parts, for every `p`, `δ` and `E` as above: (1) there
is an abelian variety `A` over `𝔽_p` that is supersingular and carries an injective ring
homomorphism `O_E ⊗_ℤ ℤ_(p) → End_{𝔽_p}(A) ⊗_ℤ ℤ_(p)`; (2) there is such an `A` that is
superspecial. A disproof of `main`, that is some `p`, `δ`, `E` as above for which no such `A`
exists in part 1 or in part 2, answers no.

## Modelling choices

* `𝔽_p` is `ZMod p`, `ℤ_p` is `ℤ_[p]` (Mathlib's `PadicInt`), and `ℤ_(p)` is the localization of
  `ℤ` at the prime ideal `(p)`. The prime `p` is odd: `p ≠ 2`.
* The field `E` is any number field of degree `2` over `ℚ` containing a square root of `-δ`, which
  is the same as `E ≃ ℚ(√-δ)` (as `-δ < 0` is not a rational square). The squarefree positive
  integer `δ` is a natural number with `Squarefree δ` (which excludes `0`) and `p ∣ δ`. Since `δ`
  is squarefree, `δ/p` is a natural number prime to `p`, hence a unit of `ℤ_p`, and for a unit
  being a square in `ℤ_p` is the same as being a square in `ℤ_p^×`; the hypothesis is stated as
  `δ/p` not being a square in `ℤ_[p]`. The ramification of `p` in `E` follows from `p ∣ δ`.
* Abelian varieties follow the Stacks convention (Tag 03RO), as in
  `Mathlib.AlgebraicGeometry.Group.Abelian` and in the merged statement mo-164962: a group
  object in schemes over `Spec k` (fibre products over `Spec k`) whose structure morphism is
  proper and geometrically integral. We use bundled commutative group objects (`CommGrp`),
  which loses nothing since such group schemes are commutative (Stacks Tag 0BFD). Elliptic
  curves are the abelian varieties of dimension `1`.
* `End_{𝔽_p}(A)` is the ring of endomorphisms of `A` as a group scheme over `𝔽_p` (defined over
  `𝔽_p`, not only over an algebraic closure), with pointwise addition and with composition as
  multiplication, encoded as in the merged statement mo-298614. By rigidity every morphism of
  abelian varieties preserving the identity is a homomorphism, so nothing is lost.
* `O_E ⊗ ℤ_(p)` and `End_{𝔽_p}(A) ⊗ ℤ_(p)` are Mathlib tensor products over `ℤ` with the
  multiplication `(a ⊗ x)(b ⊗ y) = ab ⊗ xy` and unit `1 ⊗ 1`, and `ι_A` is an injective unital
  ring homomorphism (an `O_E`-action). It is automatically `ℤ_(p)`-linear, as a ring map out of
  `ℤ_(p)` is unique.
* Dimension: the Krull dimension of the underlying topological space (`topologicalKrullDim`).
* For the algebraically closed field `K ⊇ k` we take `AlgebraicClosure (ZMod p)`; the asker
  says that some and all choices of `K` give the same notion.
* The base change `A ⊗_k K` is the pullback along `Spec K → Spec k` with its induced group
  structure, and `𝓔^g` is the `g`-fold fibre product over `Spec K` as a group scheme (`𝓔^0` is
  `Spec K`).
* `𝓔[p](K) = 0`: no nonzero `K`-point of `𝓔` (section of the structure morphism, with the group
  law induced by the group scheme structure) is killed by `p`.
* An isogeny is a homomorphism of group schemes that is finite and surjective on the underlying
  schemes (between abelian varieties: surjective with finite kernel), as in mo-164962. The
  direction `A_K → 𝓔^g` is immaterial, isogeny being symmetric for abelian varieties.
* Superspecial: an isomorphism of group schemes `A_K ≅ 𝓔^g`. An isomorphism is an isogeny, so
  superspecial implies supersingular here as well.
* No positive-dimension hypothesis is needed: for `A = 0` the ring `End(A) ⊗ ℤ_(p)` is zero, and
  `O_E ⊗ ℤ_(p)` is not, so injectivity forces `dim A > 0`.
-/

namespace OMA.S_mo_473833

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct NumberField

noncomputable section

universe u

/-- Schemes over `Spec K`, with the cartesian monoidal structure given by fibre products. -/
abbrev SchemeOver (K : Type u) [Field K] := Over (Spec (CommRingCat.of K))

/-- An abelian variety over `K`: a (commutative) group scheme over `K` whose structure morphism
is proper and geometrically integral. -/
def IsAbelianVariety {K : Type u} [Field K] (A : CommGrp (SchemeOver K)) : Prop :=
  IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

/-- The endomorphisms of a commutative group scheme `G` over `K` (homomorphisms of group schemes
`G → G` over `K`), written additively. -/
abbrev EndAdd {K : Type u} [Field K] (G : CommGrp (SchemeOver K)) : Type _ :=
  Additive (G.toGrp ⟶ G.toGrp)

/-- Pointwise product of homomorphisms into a commutative group object. -/
instance {K : Type u} [Field K] (G : CommGrp (SchemeOver K)) :
    CommGroup (G.toGrp ⟶ G.toGrp) :=
  inferInstanceAs
    (CommGroup ((yonedaCommGrpGrpObj G).obj (Opposite.op G.toGrp)))

/-- The endomorphism ring: pointwise addition, and composition as multiplication
(`f * g` is `g` followed by `f`). -/
instance {K : Type u} [Field K] (G : CommGrp (SchemeOver K)) :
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

/-- Base change of commutative group schemes along `Spec K → Spec k`: the fibre product with
`Spec K` over `Spec k`, with the induced group structure. -/
abbrev baseChange (k K : Type u) [Field k] [Field K] [Algebra k K] :
    CommGrp (SchemeOver k) ⥤ CommGrp (SchemeOver K) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapCommGrp

/-- The power `G^n` of a group scheme over `K`: the `n`-fold fibre product over `Spec K` with
the product group structure (`G^0` is `Spec K`, the trivial group scheme). -/
def powGrp {K : Type u} [Field K] (G : Grp (SchemeOver K)) : ℕ → Grp (SchemeOver K)
  | 0 => 𝟙_ _
  | n + 1 => powGrp G n ⊗ G

/-- The group of `K`-points of a commutative group scheme over `K`: sections of its structure
morphism, with the group law induced by the group scheme structure. -/
abbrev Points {K : Type u} [Field K] (A : CommGrp (SchemeOver K)) : Type u :=
  𝟙_ (SchemeOver K) ⟶ A.X

/-- A supersingular elliptic curve over `K`: an abelian variety of dimension `1` over `K` such
that no nonzero `K`-point is killed by `p` (the asker's condition `𝓔[p](K) = 0`, used with `K`
algebraically closed). -/
def IsSupersingularEllipticCurve (p : ℕ) {K : Type u} [Field K]
    (Ec : CommGrp (SchemeOver K)) : Prop :=
  IsAbelianVariety Ec ∧ topologicalKrullDim Ec.X.left = 1 ∧
    ∀ P : Points Ec, P ^ p = 1 → P = 1

/-- An isogeny: a homomorphism of group schemes that is finite and surjective on the underlying
schemes. -/
def IsIsogeny {K : Type u} [Field K] {A B : Grp (SchemeOver K)} (f : A ⟶ B) : Prop :=
  IsFinite f.hom.hom.left ∧ Surjective f.hom.hom.left

/-- `A` over `k` is supersingular: if `A` has dimension `g`, then over the algebraic closure `K`
of `k` the base change `A_K` is isogenous to `𝓔^g` for some supersingular elliptic curve `𝓔`
over `K`. -/
def IsSupersingular (p : ℕ) {k : Type} [Field k] (A : CommGrp (SchemeOver k)) : Prop :=
  ∃ g : ℕ, topologicalKrullDim A.X.left = g ∧
    ∃ Ec : CommGrp (SchemeOver (AlgebraicClosure k)), IsSupersingularEllipticCurve p Ec ∧
      ∃ f : ((baseChange k (AlgebraicClosure k)).obj A).toGrp ⟶ powGrp Ec.toGrp g, IsIsogeny f

/-- `A` over `k` is superspecial: if `A` has dimension `g`, then over the algebraic closure `K`
of `k` the base change `A_K` is isomorphic, as a group scheme, to `𝓔^g` for some supersingular
elliptic curve `𝓔` over `K`. -/
def IsSuperspecial (p : ℕ) {k : Type} [Field k] (A : CommGrp (SchemeOver k)) : Prop :=
  ∃ g : ℕ, topologicalKrullDim A.X.left = g ∧
    ∃ Ec : CommGrp (SchemeOver (AlgebraicClosure k)), IsSupersingularEllipticCurve p Ec ∧
      Nonempty (((baseChange k (AlgebraicClosure k)).obj A).toGrp ≅ powGrp Ec.toGrp g)

/-- The ideal `(p)` of `ℤ` is prime. -/
instance (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

/-- `ℤ_(p)`: the localization of `ℤ` at the prime ideal `(p)`. -/
abbrev Zloc (p : ℕ) [Fact p.Prime] := Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- For every odd prime `p`, every squarefree `δ` with `p ∣ δ` and `δ/p` not a square in `ℤ_p`,
and every imaginary quadratic field `E ≃ ℚ(√-δ)`: (1) some supersingular abelian variety `A` over
`𝔽_p` has an injective ring homomorphism `O_E ⊗ ℤ_(p) → End_{𝔽_p}(A) ⊗ ℤ_(p)`, and (2) some
superspecial abelian variety `A` over `𝔽_p` has one as well. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ δ : ℕ, Squarefree δ → p ∣ δ → ¬ IsSquare (((δ / p : ℕ) : ℤ_[p])) →
      ∀ (E : Type) [Field E] [NumberField E], Module.finrank ℚ E = 2 →
        (∃ x : E, x ^ 2 = -(δ : E)) →
        (∃ A : CommGrp (SchemeOver (ZMod p)), IsAbelianVariety A ∧ IsSupersingular p A ∧
          ∃ iota : (𝓞 E ⊗[ℤ] Zloc p) →+* (EndAdd A ⊗[ℤ] Zloc p), Function.Injective iota) ∧
        (∃ A : CommGrp (SchemeOver (ZMod p)), IsAbelianVariety A ∧ IsSuperspecial p A ∧
          ∃ iota : (𝓞 E ⊗[ℤ] Zloc p) →+* (EndAdd A ⊗[ℤ] Zloc p), Function.Injective iota) := by
  sorry

end

end OMA.S_mo_473833

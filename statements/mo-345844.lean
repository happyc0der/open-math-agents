import Mathlib

/-!
# Abstract characterization of group von Neumann algebra (II1 factor)

Source: https://mathoverflow.net/questions/345844 (Sebastien Palcoux, 2019)
Credit: @happyc0der

## The question (source, verbatim)

> Question: Is a `II₁` factor with an involutory antiautomorphism stably isomorphic to a
> crossed product `A ⋊ G`, with `A` an abelian von Neumann algebra and `G` a group?

Context given in the source: Sakai asked whether every `II₁` factor is a group von Neumann
algebra `LΓ`. Connes (1975) found a `II₁` factor not anti-isomorphic to itself, Jones (1980) one
anti-isomorphic to itself but without involutory antiautomorphisms, Ioana (2010) factors whose
amplifications `M^t` (`t ≠ 1`) admit involutory antiautomorphisms but are not group von Neumann
algebras, and Boutonnet (2013) crossed products `L^∞(X, μ) ⋊ Γ` by free ergodic pmp actions of
ICC groups that are not stably isomorphic to a group von Neumann algebra; the source writes the
latter notion as being of the form `(LΓ)^t`. The source recalls that `A ⋊ G` can be a factor
without the action being free, for example `A = ℂ` gives `A ⋊ G = LG`, and remarks that a Kac
algebra generating a `II₁` factor not stably isomorphic to any `A ⋊ G` would be very
interesting.

## What `main` asserts

`main` asserts the affirmative answer: for every type `II₁` factor `M`, on any complex Hilbert
space `H`, that has an involutory antiautomorphism, there are an abelian von Neumann algebra `A`
on a Hilbert space `K`, a group `G` and an action `α` of `G` on `A` by `⋆`-automorphisms such
that the crossed product `N = A ⋊_α G` is finite and `M ⊗̄ B(ℓ²) ≅ N ⊗̄ B(ℓ²)`, that is,
`N ≅ M^t` for a real `t > 0`. A disproof of `main` answers the question negatively.

## Modelling choices

* Von Neumann algebras are concrete, Mathlib's `VonNeumannAlgebra H` (a `⋆`-subalgebra of
  `B(H)` equal to its double commutant), as in the merged statements mo-350820, mo-322569 and
  mo-48572. Every abstract `II₁` factor has such a representation, and `H` is arbitrary.
* A factor is a von Neumann algebra on a nonzero space whose center is `ℂ · 1`. A `II₁` factor
  is an infinite-dimensional factor with a faithful normal tracial state. The state is a function
  `τ : B(H) → ℂ` that on `M` is `ℂ`-linear, normalized, tracial, positive (`τ (a⋆ a)` real and
  nonnegative), faithful, and normal: for every nonempty upward-directed family of positive
  elements of `M` whose least upper bound `a` (Loewner order of Mathlib on `B(H)`) lies in `M`,
  `re τ a` is the least upper bound of the values `re τ b`. For a von Neumann algebra these
  suprema exist for bounded families and lie in the algebra.
* An involutory antiautomorphism is a map `θ` with `θ M ⊆ M` that on `M` is `ℂ`-linear,
  anti-multiplicative, `⋆`-preserving and satisfies `θ (θ x) = x`; bijectivity on `M` follows.
  This is the linear notion of Connes and Jones, and the one on the problem page.
* Crossed product: the regular representation on `ℓ²(G, K)` (Mathlib's `lp`, exponent 2), with
  `(π a ξ) g = α g⁻¹ a (ξ g)` and `(λ h ξ) g = ξ (h⁻¹ g)`; `A ⋊_α G` is the double commutant of
  the operators `π a` and `λ h`, which is the von Neumann algebra they generate since this set is
  closed under adjoints. As in the merged statement mo-342588 the operators enter through their
  coordinate formulas (`d` for `π`, `w` for `λ`). Such operators exist for every action, because
  `⋆`-automorphisms of the C⋆-algebra `A` are isometric, and they satisfy the covariance relation
  `λ h * π a * λ h⁻¹ = π (α h a)`. The action is arbitrary (not assumed free, ergodic or trace
  preserving), `G` is any discrete group, and `A = ℂ` gives `LG`.
* Stable isomorphism: the source and the problem page define `M` stably isomorphic to `N` as
  `M^t ≅ N` for some real `t > 0`. This is encoded as: `N` has a faithful normal tracial state,
  and `M ⊗̄ B(ℓ²(ℕ)) ≅ N ⊗̄ B(ℓ²(ℕ))` as `⋆`-algebras. For a `II₁` factor `M` the two agree:
  given such an isomorphism, `N` is a `II₁` factor and `N ≅ p (M ⊗̄ B(ℓ²)) p ≅ M^t`, where
  `p` is the projection of `M ⊗̄ B(ℓ²)` corresponding to `1 ⊗ e₁₁` of `N ⊗̄ B(ℓ²)`, a finite
  projection, and `t` is its trace; conversely `M^t ⊗̄ B(ℓ²) ≅ M ⊗̄ B(ℓ²)`. The finiteness of
  `N` is required on purpose: without it the statement would also accept a `II_∞` crossed
  product with `M ⊗̄ B(ℓ²) ≅ A ⋊ G` (the case `t = ∞`), which the source does not ask for.
  Here `S ⊗̄ B(ℓ²(ℕ))` is the set of operators on `ℓ²(ℕ, H)` all of whose matrix entries lie
  in `S`; for a von Neumann algebra `S` this is the commutant of `S' ⊗ 1`, the von Neumann
  tensor product. `⋆`-isomorphisms of von Neumann algebras are automatically normal.
* No separability is assumed, as in the source. `H`, `K` and `G` live in one universe; this
  loses nothing, because `G` embeds into the unitary group of `N ≅ M^t` and `A` into `N`, and
  the crossed product does not depend on the faithful normal representation of `A` (one may use
  the GNS representation of the restricted trace), so suitable `K` and `G` can always be chosen
  of size bounded by that of `M`.

## Status

No answer on MathOverflow. Donvil and Vaes, W⋆-superrigidity for cocycle twisted group von
Neumann algebras, Invent. Math. 240 (2025) 193-260, arXiv:2401.06053, Theorem B(i), construct
separable `II₁` factors `N₀ = M₀ ∗ L(Λ)`, with `Γ`, `Λ` in a class `C` of groups of the paper
and `M₀ = (A₀, τ₀)^Γ ⋊ (Γ × Γ)` a left-right Bernoulli crossed product over a discrete abelian
base with non-uniform trace, such that no amplification `N₀^t`, `t > 0`, is isomorphic to a
cocycle twisted von Neumann algebra of a discrete pmp groupoid. The paper does not state that
`N₀` has an involutory antiautomorphism (in the proof of its Theorem 7.2 it identifies `N₀^op`
with `N₀`), but it has one: `a u_g ↦ u_g⋆ a` on the crossed product `M₀` with abelian base,
`u_g ↦ u_{g⁻¹}` on `L(Λ)`, and their free product, all trace preserving. A separable
`II₁` factor `A ⋊ G` with `A` abelian is the von Neumann algebra of the action groupoid of a pmp
action of a countable group. Together this indicates that the answer is no, so that `main` is
false. This argument is assembled here from the paper and is not checked in Lean.
-/

namespace OMA.S_mo_345844

universe u

/-- Bounded operators on a complex normed space. -/
abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V

/-- The Hilbert space `ℓ²(I, H)` of square-summable families in `H` indexed by `I`. -/
abbrev L2 (I : Type*) (H : Type*) [NormedAddCommGroup H] := lp (fun _ : I => H) 2

/-- The `(i, j)` matrix entry of an operator `x` on `ℓ²(I, H)`, as a map `H → H`. -/
noncomputable def entry {I H : Type*} [DecidableEq I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : Op (L2 I H)) (i j : I) (v : H) : H :=
  x (lp.single 2 j v) i

/-- A von Neumann algebra on a nonzero Hilbert space is a factor if its center consists of the
scalar multiples of the identity. -/
def IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial H ∧ ∀ z : Op H, z ∈ M → z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : Op H)

/-- `τ` restricts to a faithful normal tracial state on the set `S` of operators: normalized,
additive and `ℂ`-homogeneous on `S`, tracial, positive, faithful, and normal (for a nonempty
upward-directed family `F` of positive elements of `S` with least upper bound `a ∈ S` in the
Loewner order, `re τ a` is the least upper bound of `re τ` on `F`). -/
def IsFaithfulNormalTracialState {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (S : Set (Op V)) (τ : Op V → ℂ) : Prop :=
  τ 1 = 1 ∧
  (∀ a ∈ S, ∀ b ∈ S, τ (a + b) = τ a + τ b) ∧
  (∀ (c : ℂ), ∀ a ∈ S, τ (c • a) = c * τ a) ∧
  (∀ a ∈ S, ∀ b ∈ S, τ (a * b) = τ (b * a)) ∧
  (∀ a ∈ S, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
  (∀ a ∈ S, τ (star a * a) = 0 → a = 0) ∧
  (∀ (F : Set (Op V)) (a : Op V), F.Nonempty → DirectedOn (· ≤ ·) F →
    (∀ b ∈ F, b ∈ S ∧ 0 ≤ b) → a ∈ S → IsLUB F a →
    IsLUB ((fun b => (τ b).re) '' F) (τ a).re)

/-- A type `II₁` factor: an infinite-dimensional factor with a faithful normal tracial state. -/
def IsII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ ¬ Module.Finite ℂ M.toSubalgebra ∧
    ∃ τ : Op H → ℂ, IsFaithfulNormalTracialState (M : Set (Op H)) τ

/-- `M` has an involutory antiautomorphism: a `ℂ`-linear map `θ : M → M` with
`θ (x * y) = θ y * θ x`, `θ (x⋆) = (θ x)⋆` and `θ (θ x) = x` (hence bijective). -/
def HasInvolutoryAntiautomorphism {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∃ θ : Op H → Op H, Set.MapsTo θ M M ∧
    (∀ x ∈ M, ∀ y ∈ M, θ (x + y) = θ x + θ y) ∧
    (∀ (c : ℂ), ∀ x ∈ M, θ (c • x) = c • θ x) ∧
    (∀ x ∈ M, ∀ y ∈ M, θ (x * y) = θ y * θ x) ∧
    (∀ x ∈ M, θ (star x) = star (θ x)) ∧
    (∀ x ∈ M, θ (θ x) = x)

/-- `S ⊗̄ B(ℓ²(ℕ))`: the operators on `ℓ²(ℕ, H)` all of whose matrix entries lie in `S`. For a
von Neumann algebra `S` this is the commutant of `S' ⊗ 1`, the von Neumann tensor product. -/
def amp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : Set (Op H)) :
    Set (Op (L2 ℕ H)) :=
  {x | ∀ i j : ℕ, ∃ m ∈ S, ∀ v : H, entry x i j v = m v}

/-- A `⋆`-isomorphism from the `⋆`-algebra `S` onto the `⋆`-algebra `T`: a map restricting to a
bijection `S → T` that preserves sums, products, adjoints and complex scalar multiples. -/
def StarIsoOn {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (S : Set (Op V)) (T : Set (Op W)) : Prop :=
  ∃ Φ : Op V → Op W, Set.BijOn Φ S T ∧ ∀ x ∈ S, ∀ y ∈ S,
    Φ (x + y) = Φ x + Φ y ∧ Φ (x * y) = Φ x * Φ y ∧ Φ (star x) = star (Φ x) ∧
    ∀ c : ℂ, Φ (c • x) = c • Φ x

/-- `S` and `T` are stably isomorphic: `S ⊗̄ B(ℓ²) ≅ T ⊗̄ B(ℓ²)`. -/
def StablyIsomorphic {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (S : Set (Op V)) (T : Set (Op W)) : Prop :=
  StarIsoOn (amp S) (amp T)

/-- Affirmative answer to MathOverflow 345844: every `II₁` factor `M` with an involutory
antiautomorphism is stably isomorphic to a crossed product `N = A ⋊_α G` with `A` abelian, in
the sense `M^t ≅ N` for a real `t > 0` (`N` finite and `M ⊗̄ B(ℓ²) ≅ N ⊗̄ B(ℓ²)`). Here `d a`
and `w h` are the operators `π a` and `λ h` of the regular representation on `ℓ²(G, K)`, and `N`
is their double commutant. -/
theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H),
      IsII1Factor M → HasInvolutoryAntiautomorphism M →
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (A : VonNeumannAlgebra K) (G : Type u) (_ : Group G)
        (α : G →* (A.toStarSubalgebra ≃⋆ₐ[ℂ] A.toStarSubalgebra)),
        (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        ∀ (d : A.toStarSubalgebra → Op (L2 G K)) (w : G → Op (L2 G K)),
          (∀ a (f : L2 G K) g, d a f g = ((α g⁻¹ a : A.toStarSubalgebra) : Op K) (f g)) →
          (∀ h (f : L2 G K) g, w h f g = f (h⁻¹ * g)) →
          let N := Set.centralizer (Set.centralizer (Set.range d ∪ Set.range w))
          (∃ τ : Op (L2 G K) → ℂ, IsFaithfulNormalTracialState N τ) ∧
            StablyIsomorphic (M : Set (Op H)) N := by
  sorry

end OMA.S_mo_345844

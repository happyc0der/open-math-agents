import Mathlib

/-!
# Do integral curves on simple abelian surfaces define big line bundles?

Source: https://mathoverflow.net/questions/293223
Asked by Gonal_curve (MathOverflow, 2018-02-17; CC BY-SA). Credit: @happyc0der

## The question

Let `A` be a simple abelian surface over `ℂ`. Let `C ⊂ A` be an irreducible and reduced
one-dimensional closed subscheme. Since `A` is simple, the normalization of `C` is of genus at
least two. Let `L = O_A(C)`. Is `L` a big line bundle on `A`? The asker adds: I tried proving
that `L` is ample using Nakai-Moishezon's criterion, but I didn't manage.

The question has no answers. Its six comments (2018-02-17 and 2018-02-18) answer it. Piotr
Achinger: yes; since `C` is not an elliptic curve, there are points `x, y` of `C` such that the
translate `C' = (x - y) + C` is different from `C`; `C` and `C'` have the same class in
`NS(A)`, so `C^2 = C.C' > 0` since the two curves meet, and by Riemann-Roch `h^0(L^n)` grows
like `n^2`, so `L` is big. In a second comment he adds that a similar argument with another
curve `D` in place of `C` shows `C.D > 0`, so `L` is in fact ample by Nakai-Moishezon. The asker
spells out that argument (translate `D` so that it meets `C`) and Achinger confirms it, adding
that one may also assume that `D` is not a translate of `C` and translate `C` so that it meets
`D`; the asker thanks him. Chen Jiang remarks that `C^2 > 0` also follows from the genus formula, and `C.D > 0` from
the Hodge index theorem, since otherwise `D^2 < 0` would make `D` a rational curve, which is
impossible.

## What `main` states

`main` asserts the affirmative answer, the one given in the comments: for every simple abelian
surface `A` over `ℂ` and every closed subscheme `C` of `A` that is irreducible, reduced and
one-dimensional, the line bundle `L = O_A(C)` is big, that is `h^0(A, L^m) ≥ ε m^2` for some
real `ε > 0` and all sufficiently large `m`. A disproof of `main`, that is such a pair `A`, `C`
for which `L` is not big, would answer no. By the comments and by standard theory (see
Background) the answer is yes, so `main` is expected to be true.

## Modelling choices

* Base field. As in the source, the base field is `ℂ`. `SchemeOver` is the category of schemes
  over `Spec ℂ` with the cartesian monoidal structure given by fibre products over `Spec ℂ`.
  Group schemes over `ℂ` are its group objects (`Grp SchemeOver`) and homomorphisms of group
  schemes are the morphisms of `Grp SchemeOver`; for such a morphism `i`, `i.hom.hom.left` is
  the underlying morphism of schemes (as in mo-337494).
* Abelian variety (Stacks Project, Definition 39.9.1, Tag 0BF9): a group scheme over `ℂ` whose
  structure morphism is proper and geometrically integral (`IsAbelianVariety`, as in mo-337494
  and mo-333406). Smoothness (Stacks Tag 0BFC; Mathlib's `AlgebraicGeometry.smooth_of_grpObj`),
  projectivity (Stacks Tag 0BFA) and commutativity (Stacks Tag 0BFD; Mathlib's
  `AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`) are automatic and are
  not imposed.
* Surface: `topologicalKrullDim A.X.left = 2`, the Krull dimension of the underlying Zariski
  space, which for a variety is its dimension.
* Simple (`IsSimpleAbelianVariety`): `A` is an abelian variety whose only abelian subvarieties
  are `0` and `A`. An abelian subvariety is given by an abelian variety `B` with a homomorphism
  `i : B ⟶ A` that is a closed immersion (as in mo-337494). It is `0` exactly when `B` has
  dimension `0` (an abelian variety of dimension `0` over `ℂ` is `Spec ℂ`), and it is all of
  `A` exactly when `i` is an isomorphism (a surjective closed immersion into the reduced scheme
  `A`). For a surface this says that `A` contains no elliptic curve as an abelian subvariety.
  Over the algebraically closed field `ℂ`, simple and absolutely simple agree.
* The curve. A closed subscheme of `A` is given by a scheme `C` with a closed immersion
  `ι : C ⟶ A.X.left`. Irreducible and reduced is Mathlib's `IsIntegral C` (nonempty,
  irreducible and reduced), and one-dimensional is `topologicalKrullDim C = 1`. The point
  `c = ι (genericPoint C)` is the generic point of the image of `C`, a point of codimension one
  of `A` (by dimension theory of varieties, since `A` has dimension `2` and the closure of `c`,
  the image of `C`, has dimension `1`). The prime Weil divisor of `C` is
  `primeDivisor c`: coefficient `1` at `c` and `0` elsewhere.
* Weil divisors and orders. A Weil divisor on an integral scheme `X` is encoded as a function
  `D : X → ℤ`; only its values at the points of codimension one matter, the points `z` with
  `Order.coheight z = 1` for Mathlib's specialization order on `X`, in which the generic point
  is the top element (the convention of Mathlib's `AlgebraicGeometry.Scheme.ord`).
  `Scheme.ord f z` is Mathlib's order of vanishing of `f ∈ K(X)` at `z`: for `f` in the local
  ring `𝒪_{X,z}` it is the length of `𝒪_{X,z}/(f)`, and it is extended multiplicatively to
  `K(X)`, so it is positive at zeros and negative at poles. On `A`, which is smooth over `ℂ`,
  the local rings at points of codimension one are discrete valuation rings, and
  `Scheme.ord · z` is the normalized discrete valuation of the prime divisor with generic point
  `z`.
* Sections of `L^m`. `RiemannRochSet X D` is `L(D)`, the set of `f ∈ K(X)` with `f = 0` or
  `div f + D ≥ 0` (checked at every point of codimension one). The function field `K(A)` is a
  `ℂ`-algebra through the structure morphism (`functionFieldBase`, as in the merged statement
  mo-335003), and `h0 A.X.hom ((m : ℤ) • primeDivisor c)` is the `ℂ`-dimension of the `ℂ`-span
  of `L(m C)`, the same encoding of `H^0(X, O_X(D))` as in the merged statement
  wp-green-s-conjecture. This is `h^0(A, L^m)`: since `A` is smooth, its local rings are
  factorial and
  the prime divisor `C` is a Cartier divisor (Hartshorne, Algebraic Geometry, Prop. II.6.11);
  `L^m = O_A(m C)` (Hartshorne, Prop. II.6.13); and on the normal integral scheme `A` a rational
  function is a global section of `O_A(m C)`, viewed inside the constant sheaf `K(A)`, exactly
  when `div f + m C ≥ 0` (see Hartshorne II.6 and the proof of Prop. II.7.7), so
  `H^0(A, L^m) = L(m C)`. `L(m C)` is already a `ℂ`-subspace (orders satisfy
  `ord (f + g) ≥ min (ord f) (ord g)` and nonzero constants have order `0`), so the span
  changes nothing, and it is finite-dimensional because `A` is proper, so `Module.finrank` is
  its true dimension and not the junk value `0`.
* Big (`IsBig`). A line bundle `L` on a projective variety `X` of dimension `n` is big when its
  Iitaka dimension is `n` (Lazarsfeld, Positivity in Algebraic Geometry I, Section 2.2);
  equivalently, there is a constant `ε > 0` with `h^0(X, L^m) ≥ ε m^n` for all sufficiently
  large `m` in the semigroup `N(X, L)` of the `m` with `H^0(X, L^m) ≠ 0` (same section; see
  also Ein, Lazarsfeld, Mustata, Nakamaye and Popa, Asymptotic invariants of line bundles,
  arXiv math/0505054, footnote 2: a divisor `D` is big if `h^0(X, O_X(m D))` grows like
  `m^(dim X)` for `m` large). Here `n = 2`, and `N(A, L)` contains every `m ≥ 0` because the
  constant function `1` lies in `L(m C)`. `IsBig p D n` states that there are a real `ε > 0`
  and `N` with `ε m^n ≤ h^0(X, O_X(m D))` for all `m ≥ N`. For our `L` this is also equivalent
  to positive volume, `limsup h^0(A, L^m) / (m^2 / 2) > 0`.
* `main` takes `IsIntegral A.X.left` and `IsLocallyNoetherian A.X.left` as instance arguments,
  because `Scheme.ord` needs them. Both follow from `IsAbelianVariety A` (geometrically integral
  over a field implies integral, and proper over `Spec ℂ` implies locally of finite type, hence
  locally Noetherian), so they do not restrict `main`.
* The remark of the asker that the normalization of `C` has genus at least two is a consequence
  of the hypotheses, not an extra hypothesis, and is not imposed. The asker's attempt via the
  Nakai-Moishezon criterion (towards ampleness, which is stronger than bigness) is not part of
  the question.

## Background (not from the source, not checked in Lean)

* On a simple abelian variety every nonzero effective divisor is ample. For an effective divisor
  `D` on an abelian variety, `O(D)` is ample if and only if the group of points `x` with
  `D + x = D` is finite (Mumford, Abelian Varieties, Section 6, Application 1); on a simple
  abelian variety the reduced identity component of this group is an abelian subvariety, hence
  `0` (it is not all of `A`, since a nonzero effective divisor is not invariant under all
  translations). Ample line bundles are big, so the answer is yes.
* A direct argument for bigness: by adjunction (`K_A = 0`), `C^2 = 2 p_a(C) - 2 ≥ 2`, because
  `p_a(C)` is at least the genus of the normalization of `C`, which is at least two as the
  asker notes. By Riemann-Roch on the abelian surface `A` (`χ(O_A) = 0`),
  `h^0(m C) + h^2(m C) ≥ χ(O_A(m C)) = m^2 C^2 / 2`, and `h^2(m C) = h^0(-m C) = 0` for
  `m ≥ 1` by Serre duality, so `h^0(A, L^m) ≥ m^2` for all `m ≥ 1`.
-/

namespace OMA.S_mo_293223

open CategoryTheory AlgebraicGeometry

/-- Schemes over `Spec ℂ`, with the cartesian monoidal structure given by fibre products over
`Spec ℂ`; group schemes over `ℂ` are the objects of `Grp SchemeOver`. -/
abbrev SchemeOver := Over (Spec (CommRingCat.of ℂ))

/-- An abelian variety over `ℂ` (Stacks Tag 0BF9): a group scheme over `ℂ` whose structure
morphism is proper and geometrically integral. -/
def IsAbelianVariety (A : Grp SchemeOver) : Prop :=
  IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

/-- `A` is a simple abelian variety: an abelian variety whose only abelian subvarieties are `0`
and `A`. An abelian subvariety is an abelian variety `B` with a homomorphism `i : B ⟶ A` that is
a closed immersion; it is `0` when `B` has dimension `0` and all of `A` when `i` is an
isomorphism. -/
def IsSimpleAbelianVariety (A : Grp SchemeOver) : Prop :=
  IsAbelianVariety A ∧
    ∀ (B : Grp SchemeOver) (i : B ⟶ A), IsAbelianVariety B → IsClosedImmersion i.hom.hom.left →
      topologicalKrullDim B.X.left = 0 ∨ IsIso i.hom.hom.left

/-- The map from `ℂ` to the function field of an integral scheme `X` over `ℂ`, induced by the
structure morphism `p` (as in mo-335003). -/
noncomputable def functionFieldBase {X : Scheme} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom

open Classical in
/-- The prime Weil divisor with generic point `c`: coefficient `1` at `c` and `0` elsewhere. -/
noncomputable def primeDivisor {X : Scheme} (c : X) : X → ℤ :=
  fun z => if z = c then 1 else 0

/-- The Riemann-Roch set `L(D)` of a Weil divisor `D : X → ℤ`: the rational functions `f` with
`f = 0` or `div f + D ≥ 0`, checked at every point of codimension one, with Mathlib's order of
vanishing `Scheme.ord`. On a normal `X` and for Cartier `D` this is `H^0(X, O_X(D))`. -/
def RiemannRochSet (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (D : X → ℤ) :
    Set X.functionField :=
  {f | f = 0 ∨ ∀ z : X, Order.coheight z = 1 → 0 ≤ Scheme.ord f z + D z}

/-- `h^0(X, O_X(D))`: the `ℂ`-dimension of the `ℂ`-span of `L(D)` inside the function field,
which is a `ℂ`-algebra through the structure morphism `p`. -/
noncomputable def h0 {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (D : X → ℤ) : ℕ :=
  letI := (functionFieldBase p).toAlgebra
  Module.finrank ℂ (Submodule.span ℂ (RiemannRochSet X D))

/-- The line bundle `O_X(D)` of the Weil divisor `D` on the `n`-dimensional `X` is big: there
are a real `ε > 0` and `N` with `ε m^n ≤ h^0(X, O_X(m D))` for all `m ≥ N`. -/
def IsBig {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (D : X → ℤ) (n : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ m ≥ N, ε * (m : ℝ) ^ n ≤ (h0 p ((m : ℤ) • D) : ℝ)

/-- Let `A` be a simple abelian surface over `ℂ` and `C ⊂ A` an irreducible, reduced,
one-dimensional closed subscheme, given by a closed immersion `ι : C ⟶ A`. Then the line bundle
`L = O_A(C)` is big: `h^0(A, L^m) ≥ ε m^2` for some `ε > 0` and all large `m`. -/
theorem main :
    ∀ (A : Grp SchemeOver) [IsIntegral A.X.left] [IsLocallyNoetherian A.X.left],
      IsSimpleAbelianVariety A → topologicalKrullDim A.X.left = 2 →
      ∀ (C : Scheme) [IsIntegral C] (ι : C ⟶ A.X.left), IsClosedImmersion ι →
        topologicalKrullDim C = 1 → IsBig A.X.hom (primeDivisor (ι (genericPoint C))) 2 := by
  sorry

end OMA.S_mo_293223

import Mathlib

/-!
# Brill-Noether statement for plane curves

Source: https://mathoverflow.net/questions/281692
Asked by Kopper (MathOverflow, 2017-09-21; CC BY-SA). Credit: @happyc0der

## The question

Let `C` be a smooth curve of degree `d` in the plane. If `d` is large (at least 5 or so), then
`C` is not Brill-Noether general because it admits a `g^2_d`. What, then, is the correct
statement of Brill-Noether theory for `C`? That is: for a fixed integer `n > 0`, what is
`max {h^0(C, D) : D ∈ Pic^n(C)}`?

The asker offers a guess that they cannot prove. By Riemann-Roch and adjunction,
`h^0(C, D) = 1 + n - g + h^0(C, (d-3)H - D)`, where `H` is the class of a line restricted to
`C`, and `h^0(C, (d-3)H - D)` is the dimension of the space of curves of degree `d - 3` in the
plane containing `D`. Maximizing it means arranging the points of `D` so that they impose as
few conditions as possible on `(d-3)`-forms, and the natural way is to put them on lines: take
`⌊n/d⌋` lines containing `d` points of `C` each, plus some remainder `r < d` points, perhaps
also on a line. The `(d-3)`-forms that contain these points must contain each line, and
therefore there are either `C(d-1-⌊n/d⌋, 2) - r` or `C(d-2-⌊n/d⌋, 2)` `(d-3)`-forms containing
`D`. The asker asks: Is this optimal? How can it be proved?

The question has no answers and no comments.

## What `main` states

`main` asserts the affirmative answer: for every smooth plane curve `C` of degree `d` over `ℂ`
and every integer `n > 0`, the largest value of `h^0(C, D)` over the divisors `D` of degree
`n` is `guess d n = 1 + n - g + max (C(d-1-q, 2) - r) (C(d-2-q, 2))`, where
`g = (d-1)(d-2)/2`, `q = ⌊n/d⌋` and `r = n - q d`. It is stated with `IsGreatest`: some divisor
of degree `n` has `h^0 = guess d n`, and no divisor of degree `n` has a larger `h^0`. A disproof
of `main`, that is a smooth plane curve and an `n > 0` for which the maximum differs from the
guess, would answer no.

## Modelling choices

* Ground field. The source names no field; we work over `ℂ`, the classical setting of the
  question (Brill-Noether theory, `g^2_d`, adjunction).
* The plane. `P2` is `Proj ℂ[X₀, X₁, X₂]` for the grading by total degree, with the structure
  morphism `planeOverComplex` to `Spec ℂ` induced by the inclusion of the constants into the
  degree-zero part (as in the merged statement mo-326343).
* Smooth plane curve of degree `d` (`IsSmoothPlaneCurve i d`). `C` is an integral scheme with
  a closed immersion `i : C ⟶ P2` whose image, as a set of points of the scheme `P2`, is the
  zero locus `V(F)` of an irreducible homogeneous polynomial `F` of degree `d`, and `C` is
  smooth over `ℂ`. Since `C` is reduced and `i` is a closed immersion, `C` is the reduced
  closed subscheme of `P2` with support `V(F)`; as `(F)` is a prime, hence radical and
  saturated, homogeneous ideal, this is the plane curve `F = 0`, of degree `d`, and smoothness
  of `C` over `ℂ` is nonsingularity of that curve. Conversely every smooth plane curve of
  degree `d` arises this way, with `i` its inclusion.
* `main` takes `IsIntegral C` and `IsLocallyNoetherian C` as instance arguments, because
  `Scheme.ord` needs them. Both follow from the other hypotheses (a scheme smooth over a field
  is reduced, the image `V(F)` is irreducible and nonempty, and a closed subscheme of the
  Noetherian `P2` is Noetherian), so they restrict nothing.
* The degree `d`. The source puts no bound on `d`: at least 5 or so only explains why `C` is
  not Brill-Noether general. So `main` covers every `d`. The case `d = 0` is vacuous (an
  irreducible polynomial is not constant), and for `d = 1, 2, 3` the guess is the correct value
  `n + 1`, `n + 1`, `n` (rational and elliptic curves).
* Divisors and degree. A divisor is `D : C →₀ ℤ` supported on points of codimension one, the
  points `x` with `Order.coheight x = 1` for Mathlib's specialization order on `C` (in which
  the generic point is the top element); on the curve `C` these are its closed points. Every
  closed point has residue field `ℂ`, so the degree of `D` is the sum of its coefficients.
* `Pic^n(C)`. `h^0` only depends on the linear equivalence class of `D`, and every element of
  `Pic^n(C)` is the class of a divisor of degree `n`, so the maximum over `Pic^n(C)` is the
  maximum over divisors of degree `n`.
* `h^0(C, D)`. `RiemannRochSet C D` is `L(D)`, the set of rational functions `s` with `s = 0`
  or `div s + D ≥ 0`, checked at every point of codimension one with Mathlib's order of
  vanishing `Scheme.ord`; at a closed point of the smooth curve `C` the local ring is a
  discrete valuation ring and `Scheme.ord · x` is its normalized valuation. The function field
  is a `ℂ`-algebra through the structure morphism (`functionFieldConstants`, as
  `stalkConstants` in the merged statement wp-green-s-conjecture), and `h0` is the
  `ℂ`-dimension of the `ℂ`-span of `L(D)`, the same encoding of `H^0(C, O_C(D))` as in that
  statement. On the smooth projective curve `C`, `L(D)` is already a finite-dimensional
  `ℂ`-subspace and equals `H^0(C, O_C(D))`, so the span changes nothing and `Module.finrank`
  is its true dimension.
* The genus. `g` is the genus of `C`, given by the degree-genus formula
  `g = (d-1)(d-2)/2` (`genus d`), as in the asker's use of adjunction.
* The binomial coefficients. With `q = n / d` and `r = n % d` (natural-number division and
  remainder), `C(d-1-q, 2)` and `C(d-2-q, 2)` are computed with truncated subtraction, so that
  they are the dimensions of the spaces of forms of degree `d-3-q` and `d-4-q`, and `0` when
  that degree is negative, which is what the count of `(d-3)`-forms containing `D` means. For
  `n > d(d-3)` the guess is then `1 + n - g`, the Riemann-Roch value of a nonspecial divisor.
* Either ... or. The asker's two counts come from the two placements of the last `r` points:
  in general position, giving `C(d-1-q, 2) - r` forms when this is not negative, or on one
  more line, which must then be a component of the forms when `r ≥ d-2-q`, giving
  `C(d-2-q, 2)` forms. For `q ≤ d-2` the first count minus the second is `d-2-q-r`, so the
  first is at least the second exactly when `r ≤ d-2-q`. The guess for the maximum is the
  larger of the two counts.

## Background (not from the source, not checked in Lean)

Cools and Panizzut (The gonality sequence of complete graphs, arXiv:1605.03749) state that
the gonality sequence of a smooth plane curve of degree `d`, computed by Ciliberto (Alcune
applicazioni di un classico procedimento di Castelnuovo, 1983) and Hartshorne (Generalized
divisors on Gorenstein curves and a theorem of Noether, J. Math. Kyoto Univ. 26 (1986)
375-386), is: the least degree of a linear system of rank `r < g` is `kd - h`, where
`r = k(k+3)/2 - h` with `1 ≤ k ≤ d-3` and `0 ≤ h ≤ k` (for `r ≥ g` it is `g + r`, by
Riemann-Roch). The maximum of `h^0` over divisors of degree `n` is
`1 + max {r : the least degree of a rank r system is at most n}` (adding base points). A
computer check over `4 ≤ d ≤ 39` and `1 ≤ n ≤ d^2 + 3d` finds that this equals `guess d n`,
and that both equal Max Noether's bound in its usual form: for `0 < n ≤ d(d-3)`, writing
`n = kd - e` with `0 ≤ e < d`, `h^0 ≤ 1 + k(k+3)/2 - e` if `e ≤ k+1` and
`h^0 ≤ 1 + (k-1)(k+2)/2` if `e ≥ k+1`, while for `n > d(d-3)` every divisor is nonspecial. So
`main` is expected to be true.
-/

namespace OMA.S_mo_281692

open AlgebraicGeometry CategoryTheory Order

/-- The grading of `ℂ[X₀, X₁, X₂]` by total degree. -/
abbrev planeGrading := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ

noncomputable instance planeGradedAlgebra : GradedAlgebra planeGrading :=
  MvPolynomial.gradedAlgebra

/-- The complex projective plane, `Proj ℂ[X₀, X₁, X₂]`. -/
noncomputable abbrev P2 : Scheme := Proj planeGrading

/-- The structure morphism of the projective plane to `Spec ℂ`, induced by the inclusion of
the constants into the degree-zero part. -/
noncomputable def planeOverComplex : P2 ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero planeGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (planeGrading 0)))

/-- `i : C ⟶ P2` exhibits `C` as a smooth plane curve of degree `d`: `i` is a closed
immersion, `C` is smooth over `ℂ`, and the image of `i` is the zero locus of an irreducible
homogeneous polynomial `F` of degree `d`. For integral `C` this makes `C` the plane curve
`F = 0`. -/
def IsSmoothPlaneCurve {C : Scheme} (i : C ⟶ P2) (d : ℕ) : Prop :=
  IsClosedImmersion i ∧ Smooth (i ≫ planeOverComplex) ∧
    ∃ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous d ∧ Irreducible F ∧
      Set.range i = ProjectiveSpectrum.zeroLocus planeGrading {F}

/-- The constants of the function field: the map from `ℂ` to the function field of an
integral scheme `X` induced by the structure morphism `f`. -/
noncomputable def functionFieldConstants {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* X.functionField :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- A divisor: a finite integer combination of points of codimension one. -/
def IsDivisor {X : Scheme} (D : X →₀ ℤ) : Prop :=
  ∀ x : X, D x ≠ 0 → coheight x = 1

/-- The degree of a divisor on a curve over `ℂ`: the sum of its coefficients. -/
def degree {X : Scheme} (D : X →₀ ℤ) : ℤ :=
  D.sum (fun _ m => m)

/-- The Riemann-Roch set `L(D)`: the rational functions `s` with `s = 0` or `div s + D ≥ 0`,
checked at every point of codimension one with Mathlib's order of vanishing. -/
def RiemannRochSet (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (D : X →₀ ℤ) :
    Set X.functionField :=
  {s | s = 0 ∨ ∀ x : X, coheight x = 1 → 0 ≤ Scheme.ord s x + D x}

/-- `h^0(X, O_X(D))`: the `ℂ`-dimension of the `ℂ`-span of `L(D)` in the function field, a
`ℂ`-algebra through the structure morphism `f`. -/
noncomputable def h0 {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (D : X →₀ ℤ) : ℕ :=
  letI := (functionFieldConstants f).toAlgebra
  Module.finrank ℂ (Submodule.span ℂ (RiemannRochSet X D))

/-- The genus `(d-1)(d-2)/2` of a smooth plane curve of degree `d`. -/
def genus (d : ℕ) : ℕ := (d - 1) * (d - 2) / 2

/-- The asker's guess for the maximum of `h^0(C, D)` over divisors of degree `n`:
`1 + n - g + max (C(d-1-q, 2) - r) (C(d-2-q, 2))` with `q = n / d` and `r = n % d`, the
binomial coefficients taken with truncated subtraction (forms of negative degree count `0`). -/
def guess (d n : ℕ) : ℤ :=
  1 + (n : ℤ) - (genus d : ℤ) +
    max ((Nat.choose (d - 1 - n / d) 2 : ℤ) - ((n % d : ℕ) : ℤ))
      (Nat.choose (d - 2 - n / d) 2 : ℤ)

/-- For every smooth plane curve `C` of degree `d` over `ℂ` and every `n > 0`, the maximum of
`h^0(C, D)` over the divisors `D` of degree `n` is the asker's guess. -/
theorem main : ∀ (d : ℕ) (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (i : C ⟶ P2),
    IsSmoothPlaneCurve i d → ∀ n : ℕ, 0 < n →
      IsGreatest {h : ℤ | ∃ D : C →₀ ℤ, IsDivisor D ∧ degree D = n ∧
        h = (h0 (i ≫ planeOverComplex) D : ℤ)} (guess d n) := by
  sorry

end OMA.S_mo_281692

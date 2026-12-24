import Mathlib

/-!
# Rational point oracle for smooth projective varieties

Source: https://mathoverflow.net/questions/390552 (velko, 2021-04-19).

Question: You have an oracle that decides if a smooth projective variety over ℚ has a
ℚ-point. Can you then algorithmically decide if an arbitrary variety over ℚ has a ℚ-point?
(The asker then sketches a possible approach through resolution of singularities.)

The thread has no answers. The answer is yes by B. Poonen, Existence of rational points on
smooth projective varieties, J. Eur. Math. Soc. 11 (2009), 529-543, arXiv:0712.1782,
Theorem 1.1(i). It holds over every number field k, and the oracle is needed only for
regular (in characteristic 0: smooth) projective geometrically integral k-varieties.
Remark 1.2(c) there says that for k = ℚ this was more or less known: it follows easily from
R. Robinson's result that deciding rational zeros of polynomials over ℚ is equivalent to
deciding nontrivial rational zeros of homogeneous polynomials over ℚ. `main` asserts the
affirmative answer; a disproof of `main` would answer the question negatively.

Modelling choices.

* Inputs are finite data encoded by Mathlib's `Primcodable` instances. A `SysCode` is a
  number n of variables with a list of polynomials in x_0, ..., x_(n-1). A polynomial is a
  list of terms, each an exponent list with an integer coefficient (`toPoly`). Integer
  coefficients lose nothing, since clearing denominators does not change the ideal.
* Arbitrary varieties. As in Poonen §1, a variety is a separated scheme of finite type over
  ℚ, given by finitely many affine open patches with gluing data. It has a ℚ-point iff some
  patch has one, and an affine patch is the zero set of a finite polynomial system. So
  deciding ℚ-points of arbitrary varieties is uniformly equivalent to deciding whether a
  finite polynomial system over ℚ has a solution in ℚ^n (`HasRatPoint`, Hilbert's tenth
  problem over ℚ). `main` uses this affine form.
* Smooth projective varieties. A homogeneous system in n ≥ 1 variables with ideal I
  defines the closed subscheme V₊(I) of projective space P^(n-1) over ℚ, and every
  projective ℚ-scheme arises in this way. Its ℚ-points correspond to the nonzero rational
  solutions up to scaling (`HasProjRatPoint`). It is smooth over ℚ iff each standard
  affine chart V₊(I) ∩ D₊(x_i) is. That chart has coordinate ring
  ℚ[x_0, ..., x_(n-1)] / (I + (x_i - 1)), and smoothness of this ℚ-algebra is Mathlib's
  `Algebra.Smooth` (formally smooth and finitely presented). See `IsSmoothProjective`.
* The oracle is any function g on code numbers such that, at the code of a smooth
  projective system, g answers 1 iff its scheme has a ℚ-point; the values of g at all other
  numbers are arbitrary. `main` says that for every such g the characteristic function of
  `HasRatPoint` is computable relative to g (Mathlib's `ComputableIn`). The function being
  computed is defined with classical decidability.
* Conventions that do not change the answer. Following Poonen's definition of variety,
  the oracle here also answers on smooth projective schemes that are empty, disconnected
  or not geometrically integral. Poonen's oracle answers only on geometrically integral
  ones, so his theorem implies `main`. Conversely his oracle computes ours: a smooth
  projective scheme splits computably into connected components, and a component that is
  not geometrically integral has no ℚ-point (Poonen §9). Finally, `main` quantifies over
  the oracles g instead of asking for one reduction that works for all of them. The two
  forms are equivalent because smoothness of a given system is decidable: every valid g
  uniformly computes the particular valid oracle that answers 0 off the smooth projective
  codes, so a reduction to that oracle works for every valid g.

Checks: projective space (the empty system, n ≥ 1) satisfies `IsSmoothProjective`; the
line pair x_0 x_1 = 0 in P^2 is homogeneous but fails it, its chart at x_2 being the node.
-/

namespace OMA.S_mo_390552

open MvPolynomial

/-- An integer polynomial, as a list of terms (exponent list, coefficient). -/
abbrev PolyCode := List (List ℕ × ℤ)

/-- A finite polynomial system: the number of variables and the list of polynomials. -/
abbrev SysCode := ℕ × List PolyCode

/-- The polynomial over ℚ in the variables `X i`, `i < n`, coded by `p`. In each term the
exponent of `X i` is entry `i` of the exponent list, or 0 if the list is shorter; further
entries are ignored. -/
noncomputable def toPoly (n : ℕ) (p : PolyCode) : MvPolynomial (Fin n) ℚ :=
  (p.map fun m => C (m.2 : ℚ) * ∏ i : Fin n, X i ^ (m.1.getD i.val 0)).sum

/-- The polynomials of a system, in its `s.1` variables. -/
def polys (s : SysCode) : Set (MvPolynomial (Fin s.1) ℚ) :=
  {f | ∃ p ∈ s.2, f = toPoly s.1 p}

/-- The affine variety of the system has a ℚ-point: the system has a solution in ℚ^n. -/
def HasRatPoint (s : SysCode) : Prop :=
  ∃ x : Fin s.1 → ℚ, ∀ f ∈ polys s, eval x f = 0

/-- For a homogeneous system, its projective scheme V₊ in P^(n-1) has a ℚ-point: the system
has a nonzero solution in ℚ^n. -/
def HasProjRatPoint (s : SysCode) : Prop :=
  ∃ x : Fin s.1 → ℚ, x ≠ 0 ∧ ∀ f ∈ polys s, eval x f = 0

/-- The system is homogeneous in n ≥ 1 variables and its projective scheme V₊ in P^(n-1) is
smooth over ℚ: each chart V₊ ∩ D₊(x_i), with coordinate ring ℚ[x] / (I + (x_i - 1)), is a
smooth ℚ-algebra. -/
def IsSmoothProjective (s : SysCode) : Prop :=
  0 < s.1 ∧ (∀ f ∈ polys s, ∃ d, f.IsHomogeneous d) ∧
    ∀ i : Fin s.1, Algebra.Smooth ℚ
      (MvPolynomial (Fin s.1) ℚ ⧸ Ideal.span (insert (X i - 1) (polys s)))

open Classical in
/-- Any oracle g that decides ℚ-points on smooth projective varieties (value 1 meaning yes)
computes the characteristic function of ℚ-solvability of polynomial systems, that is, of
ℚ-points on affine varieties, hence on all varieties. -/
theorem main : ∀ g : ℕ → ℕ,
    (∀ s : SysCode, IsSmoothProjective s →
      (g (Encodable.encode s) = 1 ↔ HasProjRatPoint s)) →
    ComputableIn {fun n => Part.some (g n)} (fun s : SysCode => decide (HasRatPoint s)) := by
  sorry

end OMA.S_mo_390552

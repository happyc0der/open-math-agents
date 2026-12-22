import Mathlib

/-!
# Unique continuation properties in general relativity

Source: https://mathoverflow.net/questions/513356
Credit: @happyc0der

## The question (quoted from the source, LaTeX lightly simplified)

> Let us define for (t,x,y,z) ∈ ℝ⁴, the operator P = ∂_t² − ∂_x² − ∂_y² − ∂_z².
> Let V be a smooth real-valued function defined on ℝ⁴, bounded as well as all its
> derivatives. Let u be a smooth function defined on ℝ⁴, vanishing on x ≤ 0, such that
> Pu + Vu = 0. The unique continuation question is: does that imply u ≡ 0?

## What `main` asserts

`main` states the uniqueness (yes) answer: every such u is identically zero. A disproof
of `main` is a counterexample, i.e. it answers no: a smooth real V, bounded with all its
derivatives, and a smooth u, not identically zero, vanishing on {x ≤ 0}, with Pu + Vu = 0
on all of ℝ⁴.

Why this direction: N. Lerner (arXiv:1601.07814, end of Section 1.1) calls the case of a
smooth real-valued V an outstanding and still open question, and writes that one may
conjecture uniqueness. For a complex-valued potential the answer is no, at least locally:
Alinhac and Baouendi (Math. Z. 220, 1995) constructed smooth complex q and u with
Pu + qu = 0 and supp u = {x ≥ 0} near a point of the timelike hyperplane {x = 0} (see also
Laurent and Léautaud, arXiv:2307.02155, Theorem 2.24). So the reality of V is essential.

## Modelling choices

* A point of ℝ⁴ is `p : Fin 4 → ℝ` with t = p 0, x = p 1, y = p 2, z = p 3. Lean puts the
  sup norm on this space. Any norm on ℝ⁴ gives the same derivatives and the same notion
  of boundedness, because all norms on ℝ⁴ are equivalent.
* `secondPartial f i p` is the second partial derivative ∂ᵢ² f at p: the second Fréchet
  derivative of f at p applied to (eᵢ, eᵢ), where eᵢ = `Pi.single i 1` is the i-th
  standard basis vector. For a C² function this equals the classical one-variable second
  derivative of s ↦ f(p with its i-th coordinate replaced by s) at s = p i.
  `waveOp f = ∂_t² f − ∂_x² f − ∂_y² f − ∂_z² f` is the operator P.
* Smooth means `ContDiff ℝ ∞` (C^∞), with `∞` from `open scoped ContDiff`. (`⊤` would
  mean analytic here, which is not what the source says.)
* V bounded as well as all its derivatives: for every k (k = 0 is boundedness of V
  itself), the k-th derivative `iteratedFDeriv ℝ k V` is bounded on ℝ⁴ in operator norm.
  On the finite-dimensional space ℝ⁴ this is the same as every partial derivative ∂^α V
  being bounded. V is also assumed smooth, separately: `iteratedFDeriv` is defined for
  every function, with junk values (such as 0) where the derivatives do not exist, so the
  bounds alone would not give smoothness.
* u is complex-valued. The source does not say whether u is real, and complex is the most
  general reading. Because P and V are real, Re u and Im u are again smooth solutions
  that vanish on {x ≤ 0}. So this statement is equivalent to the one for real-valued u.
* Vanishing on x ≤ 0 is the closed half-space {p | p 1 ≤ 0}, as written in the source.
  For continuous u this is the same as vanishing on the open half-space {x < 0}.
* The equation Pu + Vu = 0 holds pointwise at every point of ℝ⁴, and u ≡ 0 is `u = 0`.
  Like the source, the statement is global: V and u live on all of ℝ⁴, and no growth
  condition is put on u.
* Not formalized: the asker's closing question (why uniqueness from a timelike hypersurface
  such as x = 0 is important for physics) is not a mathematical statement. The remark
  that vanishing on t ≤ 0 readily forces u ≡ 0 is background, not part of the question.
-/

open scoped ContDiff

namespace OMA.S_mo_513356

/-- Points of ℝ⁴, written p = (t, x, y, z) = (p 0, p 1, p 2, p 3). -/
abbrev R4 := Fin 4 → ℝ

/-- The second partial derivative ∂ᵢ² f at p (the coordinates are t, x, y, z for
i = 0, 1, 2, 3): the second Fréchet derivative of f at p applied to (eᵢ, eᵢ), where
eᵢ = `Pi.single i 1` is the i-th standard basis vector of ℝ⁴. -/
noncomputable def secondPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R4 → F) (i : Fin 4) (p : R4) : F :=
  iteratedFDeriv ℝ 2 f p ![Pi.single i 1, Pi.single i 1]

/-- The wave operator P = ∂_t² − ∂_x² − ∂_y² − ∂_z² on ℝ⁴, applied to f at p. -/
noncomputable def waveOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R4 → F) (p : R4) : F :=
  secondPartial f 0 p - secondPartial f 1 p - secondPartial f 2 p - secondPartial f 3 p

/-- Unique continuation across the timelike hyperplane {x = 0} for P + V, with V smooth,
real-valued and bounded together with all its derivatives. Every smooth u that vanishes on
{x ≤ 0} and solves Pu + Vu = 0 on ℝ⁴ is identically zero. This is the yes answer to the
question, so a disproof of `main` answers no. -/
theorem main :
    ∀ (V : R4 → ℝ) (u : R4 → ℂ),
      ContDiff ℝ ∞ V →
      (∀ k : ℕ, ∃ C : ℝ, ∀ p : R4, ‖iteratedFDeriv ℝ k V p‖ ≤ C) →
      ContDiff ℝ ∞ u →
      (∀ p : R4, p 1 ≤ 0 → u p = 0) →
      (∀ p : R4, waveOp u p + (V p : ℂ) * u p = 0) →
      u = 0 := by
  sorry

end OMA.S_mo_513356

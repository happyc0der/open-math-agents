import Mathlib

/-!
# Analytic tetration: is it still unique without the condition at `+i∞`?

Source: https://mathoverflow.net/questions/281619
(Dmytro Taranovsky, Analytic Tetration and Natural Rates of Growth, asked 2017-09-20).

## Source claim

The post recalls that the standard analytic tetration `F` (Kneser's solution) is the unique
analytic function defined everywhere on `ℂ` except on the ray from `-2` to `-∞` such that
`F(0) = 1`, `F(conj z) = conj (F(z))`, `F(z+1) = e^(F(z))` and `lim_{y → ∞} F(x+iy) = L_e`,
where `L_e ≈ 0.318 + 1.337i` is the unique fixed point of the logarithm in the upper half-plane
(in the linked question 283816 the asker attributes this characterization to Paulsen and
Cowgill 2017). Saying that part of the evidence for a natural growth rate could come from the
uniqueness of `F`, the post then asks:

  Is `F` the unique analytic function defined everywhere on `ℂ` except on the ray from `-2`
  to `-∞` such that `F(0) = 1`, `F(conj z) = conj (F(z))` and `F(z+1) = e^(F(z))`?

In other words: does uniqueness survive when the limit condition at `+i∞` is dropped?

## What is formalized, and what is left out

* Formalized: the yes/no question above, the one precise mathematical question of the post.
* Left out: the main question of the post (what evidence is there that `F` has a natural
  asymptotic growth rate at non-integer arguments, with the alternatives (a), (b), (c)), the
  follow-up (if `F` is not unique, how the limit condition is connected with `F` and
  fractional exponentiation having a natural growth rate on the real line), and the remarks on
  fractional exponentiation and on measures on `ℕ`. These are informal: the post itself says
  that naturalness of growth rates is difficult to pin down formally.

## Modelling choices

* `cutPlane` is `ℂ` with the closed ray `(-∞, -2]` removed: a point is removed exactly when
  its imaginary part is `0` and its real part is at most `-2`. The point `-2` itself has to be
  removed: the conditions force `F(-1) = 0` (`F(-1)` is real by the symmetry, and
  `e^(F(-1)) = F(0) = 1`), and then `e^(F(-2)) = F(-1) = 0` has no solution. The set is open,
  contains `0`, and is stable under `z ↦ z + 1` and under conjugation, so every condition
  below only evaluates `F` at points of the cut plane.
* Analytic on the cut plane is `AnalyticOnNhd ℂ F cutPlane` (on this open set the same as
  complex differentiable).
* Functions are total maps `ℂ → ℂ`; their values on the removed ray are irrelevant and
  unconstrained. The three identities are required for every `z` in `cutPlane`; `conj` is
  complex conjugation (`starRingEnd ℂ`) and the exponential is `Complex.exp` (base `e`).
* Two solutions are compared on the cut plane only (`Set.EqOn`): a solution changed at
  points of the ray is still a solution.
* The limit condition `lim_{y → ∞} F(x+iy) = L_e` is deliberately absent: dropping it is the
  point of the question.

## What `main` asserts

`main` asserts the positive answer: any two functions with these properties agree on the cut
plane, i.e. there is at most one such function. Kneser's tetration has all of these properties
(as the post recalls; Kneser 1950, Paulsen and Cowgill 2017), so `main` is equivalent to:
Kneser's `F` is the unique such function. A disproof of `main` (two solutions that differ
somewhere on the cut plane) answers no. The asker does not say which answer is expected;
`main` takes the positive direction, which is the answer conjectured by Trappmann and
Kouznetsov (see Status below).

A more literal variant would add, for the first function only, the extra condition
`lim_{y → ∞} F(x+iy) = L_e` of the characterization recalled above. That variant follows from
`main`, and conversely implies `main` because Kneser's function satisfies all of its
hypotheses.

## Status

When read on 2026-12-24 the question had no answers and no comments on MathOverflow.

The question is exactly the case of base `e` of a conjecture of Trappmann and
Kouznetsov (Uniqueness of holomorphic Abel functions at a complex fixed point pair,
Aequationes Math. 81 (2011), 65–76, Section 2; arXiv:1006.3981): holomorphy on
`ℂ ∖ (-∞, -2]` together with `f(conj z) = conj (f(z))` there implies uniqueness of the
solution of `f(0) = 1`, `f(z+1) = exp(f(z))`. They conjectured the positive answer, which is
what `main` asserts.

The abstract of Paulsen and Cowgill (Solving `F(z+1) = b^F(z)` in the complex plane,
Adv. Comput. Math. 43 (2017), 1261–1282) says that natural conditions are found which force
Kneser's solution to be the unique solution, and that this answers a conjecture posed by
Trappmann and Kouznetsov. The paper of Trappmann and Kouznetsov states a second conjecture
(Section 5: Kouznetsov's numerical method converges and its result satisfies their
uniqueness criterion), so the abstract need not refer to the conjecture above. The
uniqueness theorem of Paulsen and Cowgill, as summarized by Wikipedia (Tetration), by the
asker in MathOverflow 283816 and in a 2021 Tetration Forum thread (tetrationforum.org,
thread 1334, where dropping the condition is discussed as unresolved), assumes the
condition at `±i∞`.

An unrefereed arXiv preprint of J. D. Nixon (arXiv:2104.01990, 2021) claims a solution that
is holomorphic on the cut plane and real on `(-2, ∞)`, which its author then expected to differ
from Kneser's (that would answer no); in a later report (arXiv:2208.05328, 2022) the same
author writes that this kind of construction should give Kneser's tetration.

The formalizer could not read the full text of the paper of Paulsen and Cowgill and knows of
no result that settles the question without the condition at `±i∞`. A reader with access to
that paper should check its introduction: if it proves the statement without the condition at
`±i∞`, the question is settled positively and `main` is a known theorem; if it exhibits a
second solution, holomorphic on the cut plane with the symmetry, the answer is no and `main`
is false.
-/

namespace OMA.S_mo_281619

open ComplexConjugate

/-- The cut plane `ℂ ∖ (-∞, -2]`: the complex plane with the closed ray from `-2` to `-∞`
removed (a point is removed iff its imaginary part is `0` and its real part is `≤ -2`). -/
def cutPlane : Set ℂ := {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ -2)}

/-- `F` is analytic on the cut plane and satisfies there the three conditions of the question:
`F 0 = 1`, `F (conj z) = conj (F z)` and `F (z + 1) = exp (F z)`. The limit condition at `+i∞`
is intentionally not included. -/
def IsAnalyticTetration (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F cutPlane ∧
  F 0 = 1 ∧
  (∀ z ∈ cutPlane, F (conj z) = conj (F z)) ∧
  (∀ z ∈ cutPlane, F (z + 1) = Complex.exp (F z))

/-- Positive answer to the question: any two analytic functions on the cut plane with
`F 0 = 1`, `F (conj z) = conj (F z)` and `F (z + 1) = exp (F z)` agree on the cut plane
(so Kneser's tetration is the only one). A disproof answers no. -/
theorem main :
    ∀ F G : ℂ → ℂ, IsAnalyticTetration F → IsAnalyticTetration G →
      Set.EqOn F G cutPlane := by
  sorry

end OMA.S_mo_281619

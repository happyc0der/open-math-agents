import Mathlib

/-!
# Existence of complementary pairs of foliations on spheres

Source: https://mathoverflow.net/questions/278349
Asked by Marc Nardmann (MathOverflow, 2017-08-09; CC BY-SA). Credit: @happyc0der

## The question

Closely paraphrased. Let M be an n-manifold and 0 ≤ k ≤ n. A (k, n-k)-bifoliation on M is a
pair (𝓔, 𝓕) of C^∞ nonsingular foliations of M, of dimensions k and n-k, which are
complementary (transverse) in the sense that TM is the internal direct sum of T𝓔 and T𝓕.
For the sphere S^n the asker asks (Q1) for which k it admits a (k, n-k)-bifoliation, and lists
known facts: every manifold has a (0, n)-bifoliation; swapping the two foliations exchanges k and
n-k; for 1 ≤ k ≤ n-1, n must be odd since TS^n does not split for even n; every odd-dimensional
manifold has a (1, n-1)-bifoliation (Thurston); if TS^n splits off a bundle of rank k ≤ n/2 it
splits off a trivial one of rank k (Steenrod), so the vector field problem restricts the range.
It also recalls results on plane fields and foliations of spheres (Tamura-Sato, Thurston, and the
3-dimensional foliation of S^(4m+3) by the fibres of S^3 → S^(4m+3) → ℍP^m).
The general problem raises (in particular about k = 2):

Q2. Can you prove for some n (necessarily n = 4m+3 ≥ 7) and some k ∈ {2, ..., n-2} that S^n
admits a (k, n-k)-bifoliation?

Q3. Can you prove, for some k and some n-manifold M, that M admits no (k, n-k)-bifoliation but
admits foliations 𝓔, 𝓕 of dimensions k and n-k such that T𝓕 is homotopic to a subbundle of TM
complementary to T𝓔? For instance, can you prove for some m that S^(4m+3) does not admit a
(2, 4m+1)-bifoliation?

Q4 asks what is known about k-dimensional foliations of S^n for 4 ≤ k < n/2, and a last question
asks about other regularity (for example C^1). In a comment the asker says he would accept an
answer with a single example concerning Q2 or Q3. The question has no answers on MathOverflow.

## What `main` states

`main` is Q2, asserted affirmatively: there are natural numbers n and k with 2 ≤ k ≤ n - 2 such
that the unit sphere S^n in ℝ^(n+1) carries a (k, n-k)-bifoliation (`HasBifoliation n k`). The
asker does not conjecture an answer; `main` is the literal existence question. A proof of `main`
is a construction answering Q2. A disproof shows that no sphere has a bifoliation in that range;
together with the known cases above this answers Q1 completely (S^n has a (k, n-k)-bifoliation
exactly for k ∈ {0, n}, and for k ∈ {1, n-1} when n is odd), and it gives the sphere instance of
Q3 for every m ≥ 1 (for m = 0, S^3 does have a (2, 1)-bifoliation by the known cases).

## Modelling choices

* The sphere. S^n is the unit sphere `Metric.sphere 0 1` in ℝ^(n+1) = `EuclideanSpace ℝ (Fin (n + 1))`
  (`UnitSphere n`), with its standard smooth structure as an embedded submanifold. Its tangent
  space at x is the orthogonal complement of x (`tangentSpace x`), which is the range of the
  derivative of the inclusion (Mathlib's `range_mvfderiv_subtypeVal`).
* Foliations through Frobenius. Mathlib has no foliations. A C^∞ nonsingular (regular)
  k-dimensional foliation is determined by its tangent distribution, a C^∞ rank-k subbundle of
  the tangent bundle, and by the global Frobenius theorem the tangent distributions of C^∞
  foliations are exactly the involutive C^∞ distributions. So a foliation is recorded by its
  tangent distribution D (`IsFoliation n k D`), and T𝓔, T𝓕 become the two distributions E, F.
* Distributions (`IsSmoothDistribution n k D`). D assigns to every point x of S^n a linear
  subspace D x ⊆ x^⊥ of dimension k. Smoothness: every point has a neighbourhood in S^n on which
  D is pointwise spanned by the values of finitely many C^∞ maps ℝ^(n+1) → ℝ^(n+1). As the rank is
  constant, this is the local frame criterion for smooth subbundles (k of the maps that are
  independent at the point stay independent nearby and span D there). Conversely, multiplying a
  smooth local frame of D near a point by a bump function on S^n that equals 1 near the point,
  and extending radially with a cutoff near 0, gives C^∞ maps on ℝ^(n+1) that agree with the
  frame near the point.
* Involutivity (`IsInvolutive D`). For all C^∞ maps X, Y : ℝ^(n+1) → ℝ^(n+1) whose values at
  every point y of S^n lie in D y, the ambient Lie bracket [X, Y](y) = DY(y)(X y) - DX(y)(Y y)
  lies in D y for every y in S^n. Such fields are tangent to S^n along S^n, their restrictions are
  vector fields on S^n, and the ambient bracket restricts to the intrinsic one; every C^∞ section
  of D on S^n is the restriction of such an ambient field (extension as above); and involutivity
  for global sections is equivalent to involutivity for local sections (bump functions; the
  bracket is local). The sign convention of the bracket does not matter for membership.
* C^∞ is `ContDiff ℝ ∞`, where ∞ is the scoped notation for the coercion of ⊤ : ℕ∞. It is not
  `ContDiff ℝ ⊤`, which in current Mathlib means real analytic.
* Complementarity. At every point x of S^n, E x ⊓ F x = ⊥ and E x ⊔ F x = x^⊥, that is
  T_x S^n = E x ⊕ F x. The ranks are k and n - k; in `main` 2 ≤ k ≤ n - 2, so the natural
  subtraction n - k is the true difference.
* Range. k ∈ {2, ..., n-2} is written 2 ≤ k ∧ k ≤ n - 2 (so n ≥ 4). The asker's parenthetical
  necessarily n = 4m+3 ≥ 7 is a consequence of the known results quoted in the question (Steenrod's
  theorem and Adams' solution of the vector field problem), not a hypothesis, so it is not imposed.
* Not formalized: Q1 as a classification, Q3 (in particular its sphere instance, the existence of
  an m such that S^(4m+3) has no (2, 4m+1)-bifoliation; a disproof of `main` would give it for
  every m ≥ 1), Q4, and the question about other regularity classes.
-/

namespace OMA.S_mo_278349

open scoped ContDiff InnerProductSpace Topology

/-- The ambient Euclidean space ℝ^(n+1) of the sphere S^n. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The unit sphere S^n in ℝ^(n+1). -/
abbrev UnitSphere (n : ℕ) : Set (Ambient n) := Metric.sphere 0 1

/-- The tangent space of S^n at x, realized as the orthogonal complement of x in ℝ^(n+1). -/
noncomputable abbrev tangentSpace {n : ℕ} (x : UnitSphere n) : Submodule ℝ (Ambient n) :=
  (ℝ ∙ (x : Ambient n))ᗮ

/-- `D` is a C^∞ rank-k distribution on S^n: each `D x` is a k-dimensional subspace of the
tangent space at `x`, and near every point of S^n the subspaces `D y` are spanned by the values
at `y` of finitely many C^∞ maps ℝ^(n+1) → ℝ^(n+1). -/
def IsSmoothDistribution (n k : ℕ) (D : UnitSphere n → Submodule ℝ (Ambient n)) : Prop :=
  (∀ x : UnitSphere n, D x ≤ tangentSpace x ∧ Module.finrank ℝ (D x) = k) ∧
  ∀ x : UnitSphere n, ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (X : Fin m → Ambient n → Ambient n),
    (∀ i, ContDiff ℝ ∞ (X i)) ∧
    ∀ y ∈ U, Submodule.span ℝ (Set.range fun i => X i y) = D y

/-- `D` is involutive: for C^∞ vector fields `X`, `Y` on ℝ^(n+1) whose values lie in `D` at every
point of S^n, the Lie bracket [X, Y](y) = DY(y)(X y) - DX(y)(Y y) lies in `D y` at every point
`y` of S^n. -/
def IsInvolutive {n : ℕ} (D : UnitSphere n → Submodule ℝ (Ambient n)) : Prop :=
  ∀ X Y : Ambient n → Ambient n, ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y →
    (∀ y : UnitSphere n, X y ∈ D y) → (∀ y : UnitSphere n, Y y ∈ D y) →
    ∀ y : UnitSphere n, fderiv ℝ Y y (X y) - fderiv ℝ X y (Y y) ∈ D y

/-- `D` is the tangent distribution of a C^∞ nonsingular k-dimensional foliation of S^n: by the
Frobenius theorem, a C^∞ rank-k distribution that is involutive. -/
def IsFoliation (n k : ℕ) (D : UnitSphere n → Submodule ℝ (Ambient n)) : Prop :=
  IsSmoothDistribution n k D ∧ IsInvolutive D

/-- S^n admits a (k, n-k)-bifoliation: two C^∞ nonsingular foliations of dimensions k and n - k
whose tangent distributions `E`, `F` are complementary, T_x S^n = E x ⊕ F x at every point. -/
def HasBifoliation (n k : ℕ) : Prop :=
  ∃ E F : UnitSphere n → Submodule ℝ (Ambient n),
    IsFoliation n k E ∧ IsFoliation n (n - k) F ∧
    ∀ x : UnitSphere n, E x ⊓ F x = ⊥ ∧ E x ⊔ F x = tangentSpace x

/-- Q2 of the source, asserted affirmatively: for some n and some k with 2 ≤ k ≤ n - 2 the sphere
S^n admits a (k, n-k)-bifoliation. -/
theorem main : ∃ n k : ℕ, 2 ≤ k ∧ k ≤ n - 2 ∧ HasBifoliation n k := by
  sorry

end OMA.S_mo_278349

import Mathlib

/-!
# Compact Riemann surfaces and algebraic functions

Source: MathOverflow question 70459 by Đức Anh (2011),
https://mathoverflow.net/questions/70459

The question recalls a result from Otto Forster's book on Riemann surfaces (Lectures on Riemann
Surfaces, the section on algebraic functions). Let X be a Riemann surface and
P(T) = T^n + c_1 T^(n-1) + ... + c_n in M(X)[T] an irreducible polynomial of degree n, where M(X)
is the field of meromorphic functions on X. Then there exist a Riemann surface Y, a branched
holomorphic n-sheeted covering π : Y → X and a meromorphic function F on Y such that
(π^*P)(F) = 0. Y is called the algebraic function defined by P(T). The asker leaves out the
uniqueness clause, which says that any other such triple (Z, τ, G) is related to (Y, π, F) by
exactly one fibre-preserving biholomorphic map σ : Z → Y with G = F ∘ σ.

Question: if X is a compact Riemann surface, can we consider it as an algebraic function defined
by some irreducible polynomial P(T) in M(P^1)[T]? The asker suggests looking at meromorphic
functions X → P^1 of smallest positive degree.

What main asserts: the yes answer, so a disproof of main answers no. For every compact Riemann
surface X there are a monic irreducible P in ℂ(z)[T] of some degree n, a branched holomorphic
n-sheeted covering π : X → P^1 and a meromorphic function F on X with (π^*P)(F) = 0. By the
uniqueness clause, such a triple on X itself is the same thing as X being (isomorphic to) the
algebraic function defined by P, so this is exactly the question.

Modelling choices.
* A compact Riemann surface is X : Type with a Hausdorff, connected, compact topology and an atlas
  ChartedSpace ℂ X whose transition maps are complex analytic (IsManifold 𝓘(ℂ) ω X). A compact
  manifold is second countable, so second countability is not assumed. X lives in universe 0,
  which loses no generality: a compact Riemann surface has the cardinality of the continuum, so
  it is isomorphic to one whose underlying type is in universe 0.
* M(P^1) is identified with RatFunc ℂ, the field ℂ(z) of rational functions: every meromorphic
  function on the Riemann sphere is a rational function of the coordinate z. A coefficient c pulls
  back along π to the function x ↦ c(π x), computed with RatFunc.eval.
* Meromorphic functions on X (equivalently, holomorphic maps X → P^1 that are not identically ∞)
  are functions f : X → ℂ that are meromorphic (MeromorphicAt) in the chart at every point
  (IsMeromorphicFn). MeromorphicAt ignores the value at the point itself, so f may take arbitrary
  values on a discrete (here finite) set of points, in particular at its poles; f represents the
  meromorphic function it agrees with off that set.
* The covering π : X → P^1 is a meromorphic function π on X, and n-sheeted means that all but
  finitely many w in ℂ have exactly n preimages under π (IsNSheeted). On a compact X every
  nonconstant holomorphic map to P^1 is proper with finite fibres, and its number of sheets is this
  generic fibre size, because only finitely many w are branch values or arbitrary values of π. A
  constant π has empty fibres over all w but one, so it is only 0-sheeted, while Irreducible P
  forces n ≥ 1; so π is nonconstant. Tying the number of sheets to the degree of P is what makes
  the statement nontrivial: without it, P = T - z and F = π would always do.
* (π^*P)(F) = 0 is an equation in M(X). It is stated as: the function x ↦ Σ_i c_i(π x) F(x)^i
  (pullbackEval) vanishes outside a finite set (the cofinite filter). This function agrees with the
  meromorphic function (π^*P)(F) outside a finite set (the poles of π and F, the points where π or
  F takes an arbitrary value, and the points that π maps to poles of the coefficients), and on a
  compact connected X a meromorphic function that vanishes outside a finite set is 0 by the
  identity principle. Conversely (π^*P)(F) = 0 in M(X) makes the function vanish off that finite
  set.

Status. The question has no answers on MathOverflow. Classically the answer is yes: a compact
Riemann surface X carries a nonconstant meromorphic function f (by Riemann–Roch); if f has degree n
then M(X) is a field extension of ℂ(f) of degree n, a primitive element F of this extension has a
minimal polynomial P of degree n over ℂ(f), and (X, f, F) is then the algebraic function defined
by P.
-/

namespace OMA.S_mo_70459

open scoped Manifold ContDiff

/-- f : X → ℂ is a meromorphic function on the Riemann surface X: in the chart at each point x it
is meromorphic at the image of x. MeromorphicAt does not look at the value at the point itself, so
the values of f on a discrete set of points (such as its poles) are arbitrary. Such an f stands for
a holomorphic map X → P^1 that is not identically ∞. -/
def IsMeromorphicFn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (f : X → ℂ) : Prop :=
  ∀ x : X, MeromorphicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- π : X → ℂ, standing for a holomorphic map X → P^1, is n-sheeted: all but finitely many w in ℂ
have exactly n preimages. For a nonconstant meromorphic function on a compact Riemann surface this
n is its degree, the number of sheets of the branched covering X → P^1. -/
def IsNSheeted {X : Type*} (π : X → ℂ) (n : ℕ) : Prop :=
  ∀ᶠ w in Filter.cofinite, Nat.card (π ⁻¹' {w}) = n

/-- The value at x of (π^*P)(F) = Σ_i (c_i ∘ π) F^i, where c_i in ℂ(z) is the coefficient of T^i
in P. Each c_i is evaluated at the point π x with RatFunc.eval, which returns 0 at a pole of c_i. -/
noncomputable def pullbackEval {X : Type*} (P : Polynomial (RatFunc ℂ)) (π F : X → ℂ) (x : X) :
    ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval (RingHom.id ℂ) (π x) * F x ^ i

/-- Every compact Riemann surface X is the algebraic function defined by some monic irreducible
P in ℂ(z)[T] = M(P^1)[T]: for some such P of degree n there are a branched holomorphic n-sheeted
covering π : X → P^1 (a meromorphic function on X that is n-sheeted) and a meromorphic function F
on X with (π^*P)(F) = 0 in M(X), that is, outside a finite set. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X],
    ∃ (P : Polynomial (RatFunc ℂ)) (π F : X → ℂ),
      P.Monic ∧ Irreducible P ∧ IsMeromorphicFn π ∧ IsMeromorphicFn F ∧
      IsNSheeted π P.natDegree ∧ ∀ᶠ x in Filter.cofinite, pullbackEval P π F x = 0 := by
  sorry

end OMA.S_mo_70459

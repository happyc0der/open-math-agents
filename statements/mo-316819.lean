import Mathlib

/-!
# Kähler manifolds of real dimension 6 and complex submanifolds of projective space

Source: https://mathoverflow.net/questions/316819 (asked by misha, 2018-12-03).
The post has no answers. Its one comment (Aleksandar Milivojević, 2018-12-03) remarks
that the answer is yes in all real dimensions at least 8 by Voisin
(https://arxiv.org/abs/math/0312032) and no in real dimensions at most 4, and guesses
that the problem is still open.

Does there exist a closed Kaehler manifold of real dimension 6 that is not homotopy
equivalent to a complex submanifold of CP^n for some integer n?

Reading of the question. The integer n is free: the question asks for X homotopy
equivalent to no complex submanifold of any CP^n. With one fixed n the question would
be trivial (no closed complex submanifold of CP^1 has real dimension 6).
The submanifolds are read as closed, that is compact, complex submanifolds, which by
Chow's theorem are the smooth complex projective varieties. If non-closed submanifolds
counted, the answer would trivially be no: X is real analytic, a Grauert tube of X in a
complexification is a Stein manifold that deformation retracts onto X, a Stein manifold
embeds as a closed complex submanifold of some C^N, and C^N is open in CP^N.
The comment supports this reading: it takes Voisin's theorem, which is about projective
manifolds, to answer the question with yes in real dimensions at least 8, whereas if
non-closed submanifolds counted, the argument above would give the answer no in every
dimension.

Direction. The theorem main asserts the negative answer: every closed Kähler manifold of
real dimension 6 is homotopy equivalent to a closed complex submanifold of some CP^n.
A disproof of main is an example answering the question with yes. The negative answer
is known from the literature: H.-Y. Lin, Algebraic approximations of compact Kähler
threefolds, https://arxiv.org/abs/1710.01083 (v4, 2024), proves that every compact
Kähler threefold has arbitrarily small deformations to projective manifolds, and nearby
fibres of a smooth proper family are diffeomorphic (Ehresmann). This settles the case
that the comment guesses to be open. For comparison, Voisin (Invent. Math. 157, 2004,
https://arxiv.org/abs/math/0312032) constructed compact Kähler manifolds of every complex
dimension at least 4 that are not homotopy equivalent to any projective manifold, and
Kodaira settled complex dimension 2.

Modelling choices.
- X is a compact Hausdorff space with a holomorphic atlas modelled on ℂ³ (Mathlib's
  analytic manifold structure over ℂ, model without boundary): a compact complex
  manifold of complex dimension 3, real dimension 6. Second countability follows from
  compactness. Connectedness is not assumed. This is equivalent: a disconnected
  counterexample has a connected component that is a counterexample, because finitely
  many projective manifolds of the same dimension embed disjointly in one projective
  space (put them in pairwise disjoint linear subspaces).
- Kähler means admitting a Kähler form (KahlerForm 3 X): a real two-form, given by
  its coefficients in the charts chartAt x, smooth on the chart targets and compatible
  under pullback by the holomorphic transition maps, which is closed (Mathlib's extDeriv
  vanishes in every chart), invariant under multiplication by i in both arguments
  (type (1,1)), and positive, meaning that the value on (v, i v) is positive for every
  nonzero v. The associated Riemannian metric is g(v, w) = form(v, i w). This is the
  standard definition of a Kähler manifold.
- A closed complex submanifold of CP^n, taken as ℙ ℂ (Fin (n + 1) → ℂ), is presented as a
  compact Hausdorff complex manifold Y of some complex dimension d together with an
  injective map f into projective space that near every point equals the class of a
  holomorphic nowhere zero map s to ℂ^(n+1), whose derivative is injective modulo the
  line spanned by s (this is the immersion condition for f and does not depend on the
  lift). An injective immersion of a compact manifold into the Hausdorff space CP^n is an
  embedding with closed image, so these are exactly the closed complex submanifolds,
  each biholomorphic to the corresponding Y. No topology or manifold structure on
  projective space is needed (Mathlib has none).
- The dimension d is left free, as in the source; a homotopy equivalence between nonempty
  closed manifolds forces d = 3.
- X and Y live in Type; every compact manifold embeds in a Euclidean space, so nothing
  is lost.
-/

namespace OMA.S_mo_316819

open scoped Manifold ContDiff LinearAlgebra.Projectivization ContinuousMap

/-- Complex coordinate space of dimension m. -/
abbrev Cn (m : ℕ) := Fin m → ℂ

/-- A Kähler form on a complex manifold modelled on Cn m, given by its coefficients
in the charts chartAt x: smooth real two-forms on the chart targets which agree under
pullback by the transition maps, are closed, are invariant under multiplication by i
in both arguments (type (1,1)), and are positive on every pair (v, i v) with v nonzero. -/
structure KahlerForm (m : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Cn m) X] where
  form : X → Cn m → Cn m [⋀^Fin 2]→L[ℝ] ℝ
  smooth : ∀ x : X, ContDiffOn ℝ ∞ (form x) (chartAt (Cn m) x).target
  compatible : ∀ (x y : X) (z : Cn m), z ∈ (chartAt (Cn m) x).target →
    (chartAt (Cn m) x).symm z ∈ (chartAt (Cn m) y).source →
    let τ := fun w : Cn m => chartAt (Cn m) y ((chartAt (Cn m) x).symm w)
    (form y (τ z)).compContinuousLinearMap (fderiv ℝ τ z) = form x z
  closed : ∀ x : X, ∀ z ∈ (chartAt (Cn m) x).target, extDeriv (form x) z = 0
  typeOneOne : ∀ x : X, ∀ z ∈ (chartAt (Cn m) x).target, ∀ v w : Cn m,
    form x z ![Complex.I • v, Complex.I • w] = form x z ![v, w]
  positive : ∀ x : X, ∀ z ∈ (chartAt (Cn m) x).target, ∀ v : Cn m, v ≠ 0 →
    0 < form x z ![v, Complex.I • v]

/-- An injective holomorphic immersion of a complex manifold modelled on Cn d into
complex projective n-space: near every point the map is the class of a holomorphic
nowhere zero lift s to Cn (n + 1), and a tangent vector whose image under the
derivative of s is a multiple of the value of s is zero. -/
def IsProjectiveEmbedding {d n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Cn d) Y]
    (f : Y → ℙ ℂ (Cn (n + 1))) : Prop :=
  Function.Injective f ∧
    ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → Cn (n + 1),
      MDifferentiableOn 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn (n + 1)) s U ∧
      ∀ z ∈ U, ∃ hz : s z ≠ 0, f z = Projectivization.mk ℂ (s z) hz ∧
        ∀ (v : Cn d) (c : ℂ), c • s z = mfderiv 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn (n + 1)) s z v → v = 0

/-- Every closed Kähler manifold of real dimension 6 (complex dimension 3) is homotopy
equivalent to a closed complex submanifold of some complex projective space. This is
the negative answer to the question; a disproof would answer it with yes. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace (Cn 3) X] [IsManifold 𝓘(ℂ, Cn 3) ω X],
      Nonempty (KahlerForm 3 X) →
      ∃ (n d : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace (Cn d) Y) (_ : IsManifold 𝓘(ℂ, Cn d) ω Y)
        (f : Y → ℙ ℂ (Cn (n + 1))),
        IsProjectiveEmbedding (d := d) f ∧ Nonempty (X ≃ₕ Y) := by
  sorry

end OMA.S_mo_316819

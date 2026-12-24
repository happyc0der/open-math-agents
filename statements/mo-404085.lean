import Mathlib

/-!
# A question related to fiber bundle

Source: https://mathoverflow.net/questions/404085 (asked by piper1967 on 16 September 2021)
Credit: @happyc0der

## The source

The question, quoted (TeX dropped):

  Let f : ℂ³ → ℂ be a morphism of varieties such that it is a smooth fiber bundle.
  Can I say that the fiber is ℂ²?

The only answer (by molins, score 2) notes that f is smooth as a map of varieties, and that
if f comes from a direct product ℂ³ ≅ S × ℂ then S ≅ ℂ², citing Section 5.1 of the survey
of Asok and Østvær on A¹-homotopy theory and contractible varieties (arXiv:1903.07851),
that is, cancellation for the affine plane. It adds that it does not see why f must come
from a direct product, so it is not a complete answer.

Comments: Ben McKay asks whether a smooth morphism in the sense of algebraic geometry is
meant, or just a C^∞ fiber bundle which happens to be a morphism of varieties. A commenter
(now a deleted account) asks whether these are equivalent when source and target are smooth
varieties. Victor distinguishes the complex algebraic, complex analytic and smooth settings
and notes that in the smooth setting (f an arbitrary smooth map) the answer is no: for an
exotic ℝ⁴ called M, the product M × ℂ is diffeomorphic to ℝ⁶, because ℝ⁶ has a unique smooth
structure, and the projection M × ℂ → ℂ is such a bundle. That example is not a polynomial.

## What `main` asserts

The question is a yes/no question. It asks whether one can conclude that the fibre is ℂ²,
and the partial answer argues in that direction, so `main` asserts yes: for every polynomial
f in three variables over ℂ that is a C^∞ locally trivial fibre bundle ℂ³ → ℂ, every fibre
f⁻¹(c) is isomorphic to the affine plane as an affine variety. A disproof of `main` (such an
f together with a fibre not isomorphic to ℂ²) answers no.

## Modelling choices

* Morphism of varieties ℂ³ → ℂ: a polynomial `f : MvPolynomial (Fin 3) ℂ`, used as the map
  `x ↦ eval x f` on `Fin 3 → ℂ`.
* Smooth fiber bundle is read as written (this is also the reading of the Left to Solve
  brief): a real C^∞ locally trivial fibre bundle (`IsSmoothFiberBundle`). There is one
  smooth manifold F without boundary, modelled on ℝⁿ for some n, and every c in ℂ has an
  open neighbourhood U together with mutually inverse C^∞ maps Φ : f⁻¹(U) → U × F and
  Ψ : U × F → f⁻¹(U) commuting with the projections to U. Here ℂ³ and ℂ carry their real
  C^∞ structures and the smoothness order is `∞` (C^∞), not `ω`. Φ and Ψ are total functions
  constrained only on f⁻¹(U) and U × F. Mathlib's `FiberBundle` is topological and its
  smooth version covers only vector bundles, hence the explicit trivialisations. That n = 4,
  and that F is Hausdorff and second countable, follow from the hypothesis (F is
  homeomorphic to each fibre, a subset of ℂ³), so they are not imposed; for the same reason
  taking F in `Type` loses nothing. Holomorphic local triviality is not assumed.
* Ben McKay's other reading, a smooth morphism of algebraic geometry, is not the one taken:
  under it the answer is trivially no. The polynomial x + x²y on ℂ³ (coordinates x, y, z)
  has no critical points, yet its fibre over 0 is disconnected and its fibre over 1 is
  isomorphic to ℂ* × ℂ; it is not locally trivial near 0. A polynomial that is a C^∞ bundle
  is a submersion, hence a smooth morphism, as the answer notes.
* The fiber is ℂ² is read as: every fibre {x | f x = c} is isomorphic to the affine plane as
  an affine variety (`FiberIsoPlane`). That is, there are polynomial maps φ : ℂ³ → ℂ² and
  ψ : ℂ² → ℂ³ such that ψ maps into the fibre, φ ∘ ψ is the identity of ℂ² and ψ ∘ φ is the
  identity on the fibre. Under the hypothesis f has no critical points, so f - c is
  squarefree and this is equivalent to a ℂ-algebra isomorphism ℂ[x,y,z]/(f - c) ≃ ℂ[u,v].
* All fibres are diffeomorphic to F, and under the hypothesis they are smooth contractible
  affine surfaces. By Ramanujam's topological characterisation of the affine plane (a smooth
  contractible affine surface that is simply connected at infinity is ℂ²), asking this for
  every fibre is equivalent to asking it for one fibre, and to asking that F be
  diffeomorphic to ℝ⁴. So the choice between every fibre and the fibre, and between algebraic
  and smooth meanings of the fiber is ℂ², does not change the problem.
-/

namespace OMA.S_mo_404085

open scoped Manifold ContDiff
open MvPolynomial Set

/-- The map `f : ℂ³ → ℂ` is a real `C^∞` locally trivial fibre bundle: there is a smooth
manifold `F` (without boundary, modelled on `ℝⁿ` for some `n`) such that every `c : ℂ` has an
open neighbourhood `U` with mutually inverse `C^∞` maps `Φ : f⁻¹(U) → U × F` and
`Ψ : U × F → f⁻¹(U)` that commute with the projections to `U`. -/
def IsSmoothFiberBundle (f : (Fin 3 → ℂ) → ℂ) : Prop :=
  ∃ (n : ℕ) (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) F)
    (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ F),
    ∀ c : ℂ, ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧
      ∃ (Φ : (Fin 3 → ℂ) → ℂ × F) (Ψ : ℂ × F → (Fin 3 → ℂ)),
        (∀ x ∈ f ⁻¹' U, (Φ x).1 = f x) ∧
        (∀ p ∈ U ×ˢ (univ : Set F), f (Ψ p) = p.1) ∧
        (∀ x ∈ f ⁻¹' U, Ψ (Φ x) = x) ∧
        (∀ p ∈ U ×ˢ (univ : Set F), Φ (Ψ p) = p) ∧
        ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
          Φ (f ⁻¹' U) ∧
        ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, Fin 3 → ℂ) ∞
          Ψ (U ×ˢ (univ : Set F))

/-- The polynomial map `ℂᵐ → ℂᵏ` whose coordinates are the polynomials `P i`. -/
noncomputable def polyMap {m k : ℕ} (P : Fin k → MvPolynomial (Fin m) ℂ)
    (x : Fin m → ℂ) : Fin k → ℂ :=
  fun i => eval x (P i)

/-- The fibre `{x | eval x f = c}` is isomorphic to the affine plane `ℂ²` as an affine
variety: polynomial maps `φ : ℂ³ → ℂ²` and `ψ : ℂ² → ℂ³`, with `ψ` mapping into the fibre,
`φ ∘ ψ = id` on `ℂ²` and `ψ ∘ φ = id` on the fibre. -/
def FiberIsoPlane (f : MvPolynomial (Fin 3) ℂ) (c : ℂ) : Prop :=
  ∃ (φ : Fin 2 → MvPolynomial (Fin 3) ℂ) (ψ : Fin 3 → MvPolynomial (Fin 2) ℂ),
    (∀ y : Fin 2 → ℂ, eval (polyMap ψ y) f = c) ∧
    (∀ y : Fin 2 → ℂ, polyMap φ (polyMap ψ y) = y) ∧
    (∀ x : Fin 3 → ℂ, eval x f = c → polyMap ψ (polyMap φ x) = x)

/-- If a polynomial `f : ℂ³ → ℂ` is a `C^∞` fibre bundle, then every fibre of `f` is
isomorphic to `ℂ²` as an affine variety. -/
theorem main : ∀ f : MvPolynomial (Fin 3) ℂ,
    IsSmoothFiberBundle (fun x => eval x f) → ∀ c : ℂ, FiberIsoPlane f c := by
  sorry

end OMA.S_mo_404085

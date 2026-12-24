import Mathlib

/-!
# Lifting smooth homotopies in smooth fiber bundles

Source: https://mathoverflow.net/questions/426017
Credit: @happyc0der

## The question (MathOverflow 426017, asked 2022-07-04 by Tom Goodwillie)

The whole post: I wish I had a reference for the following fact. Every smooth bundle on
M × I is isomorphic to the pullback (via projection M × I → M) of a smooth bundle on M.

There are no answers. In the comments, Andy Putman notes that for topological bundles this is
Theorem 11.4 in Steenrod's The Topology of Fiber Bundles, and the asker answers that smoothness
is specifically what matters. Ryan Budney suggests taking a smooth (Ehresmann) connection on the
bundle over M × I and parallel translating along the I fibers. Andy Putman asks whether that
works for general smooth fiber bundles, as he only knows it when the structure group is a Lie
group, and the asker mentions a variant that flows along a lifted vector field. So a smooth
bundle here is a general smooth fiber bundle: any smooth manifold as fiber, with no reduction of
the structure group. The asker adds that it would also be good to extend the conclusion to
bundles over an n-dimensional cube, disk or simplex, perhaps by induction on n; that extension is
not part of `main`.

## What `main` states

The source asserts the fact and asks for a reference, so `main` asserts it: for every smooth
fiber bundle `p : E → M × I` with typical fiber `F` there are a smooth fiber bundle `q : E₀ → M`
with typical fiber `F` and a diffeomorphism `Φ : E → E₀ × I` with `p = (q × id) ∘ Φ`, that is
`p x = (q (Φ x).1, (Φ x).2)` for all `x`. A disproof of `main` would show that the fact is false.

## Modelling choices

* `I` is the closed unit interval `unitInterval` (the set `[0, 1]` of reals) with Mathlib's smooth
  structure of a manifold with boundary (model `𝓡∂ 1`, two charts), and `M × I` has the product
  structure (model `IM.prod (𝓡∂ 1)`). Smooth means `C^∞` (written `∞`) throughout.
* `M` is a smooth manifold in the usual sense: real, finite-dimensional, Hausdorff, second
  countable and without boundary (`IM.Boundaryless`), over an arbitrary model `IM`. The source
  does not mention boundary of `M`; we follow the usual convention that a manifold has none, so
  `M × I` has boundary `M × {0, 1}`. No compactness or connectedness is assumed for `M` or for
  the fiber.
* `IsSmoothFiberBundle IE IB IF F p` says that `p : E → B` is a smooth fiber bundle with typical
  fiber `F`: each point of `B` lies in the base set `U` of a local trivialization of `p`
  (Mathlib's `Bundle.Trivialization F p`, a homeomorphism from `p⁻¹ U` onto `U × F` whose first
  component is `p`) which is a diffeomorphism, `C^∞` on `p⁻¹ U` with `C^∞` inverse on `U × F`.
  Here `IE`, `IB`, `IF` are the models of `E`, `B`, `F`. Smoothness of `p`, and its
  surjectivity when `F` is nonempty, follow from this.
* The typical fiber `F` is a fixed smooth manifold in the same sense as `M` (Hausdorff, second
  countable, finite-dimensional, without boundary), the same for `E` and for `E₀`. Fixing it is
  the standard definition of a fiber bundle; over a connected base all fibers of a bundle are
  diffeomorphic anyway. Asking `E₀` to have the same typical fiber loses nothing, since an
  isomorphism of `E` with `E₀ × I` over `M × I` identifies the fibers of `E₀` with those of `E`.
* The total space `E` is a smooth manifold (`IsManifold IE ∞ E`) over an arbitrary model `IE`.
  Its Hausdorffness and second countability follow from local triviality, so they are not
  assumed.
* The pullback of `q : E₀ → M` along the projection `M × I → M` is the fibered product of pairs
  `((m, t), e)` with `q e = m`, which is canonically diffeomorphic to `E₀ × I` with projection
  `q × id`; we use `E₀ × I` directly. Isomorphic means isomorphic as smooth bundles over `M × I`:
  a diffeomorphism of total spaces commuting with the projections to `M × I`.
* The witness `E₀` is required to be a smooth manifold over the product model `IM.prod IF`. This
  loses nothing: a smooth fiber bundle with typical fiber `F` over `M`, whatever its model, is a
  smooth manifold over `IM.prod IF` with the same smooth structure, using the charts of `M × F`
  composed with the local trivializations. Hausdorffness and second countability of `E₀` follow
  from local triviality. `E₀` lies in the universe of `E` (the natural candidate, the restriction
  of `E` to `M × {0}`, is a subtype of `E`).

## Lean controls (scratch files, not part of this statement)

* For all manifolds `B` and `F`, the identity trivialization makes `Prod.fst : B × F → B` a
  smooth fiber bundle in the sense of `IsSmoothFiberBundle`.
* All hypotheses of `main`, instances included, are met by the product bundle
  `(R × I) × R → R × I` with `R = EuclideanSpace ℝ (Fin 1)`.
* For every product bundle `(M × I) × F → M × I`, the conclusion of `main` is proved in full,
  with `E₀ = M × F`, `q = Prod.fst` and `Φ ((m, t), f) = ((m, f), t)`.
* The empty type over a nonempty base is not a smooth fiber bundle with a nonempty fiber.
* For every `p` satisfying `IsSmoothFiberBundle`, `p` is `C^∞`, `p` is surjective when the fiber
  is nonempty, and the total space is Hausdorff when the base and the fiber are, as claimed above.
* simp (heartbeat timeout), aesop, tauto, trivial, simp_all and grind all fail on `main`.

## Background (not from the source and not checked in Lean)

Steenrod's result cited in the comments is the topological analogue. M. del Hoyo, Complete
connections on fiber bundles (arXiv:1512.03847, Indag. Math. 27 (2016) 985-990), proves that
every smooth fiber bundle admits a complete Ehresmann connection, which is the ingredient the
parallel transport argument of the comments needs when the fiber is not compact. So `main` is
expected to be true.
-/

namespace OMA.S_mo_426017

open scoped Manifold ContDiff

universe uEM uHM uM uEF uHF uF uEE uHE uE

/-- `p : E → B` is a smooth (`C^∞`) fiber bundle with typical fiber `F`, where `IE`, `IB`, `IF`
are the models of `E`, `B`, `F`: every point `b` of `B` lies in the base set `U` of a local
trivialization `e` of `p` (a homeomorphism from `p⁻¹ U` onto `U × F` whose first component is
`p`), and `e` is a diffeomorphism: it is `C^∞` on `p⁻¹ U` and its inverse is `C^∞` on `U × F`. -/
def IsSmoothFiberBundle {EE HE EB HB EF HF : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
    (IE : ModelWithCorners ℝ EE HE) (IB : ModelWithCorners ℝ EB HB)
    (IF : ModelWithCorners ℝ EF HF) (F : Type*) {E B : Type*}
    [TopologicalSpace E] [ChartedSpace HE E] [TopologicalSpace B] [ChartedSpace HB B]
    [TopologicalSpace F] [ChartedSpace HF F] (p : E → B) : Prop :=
  ∀ b : B, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet ∧
    ContMDiffOn IE (IB.prod IF) ∞ e e.source ∧
    ContMDiffOn (IB.prod IF) IE ∞ e.toOpenPartialHomeomorph.symm e.target

/-- MathOverflow 426017: every smooth fiber bundle `p : E → M × I` (with `I = [0, 1]` and typical
fiber `F`) is isomorphic over `M × I` to the pullback of a smooth fiber bundle `q : E₀ → M` along
the projection `M × I → M`; that pullback is `q × id : E₀ × I → M × I`, so the isomorphism is a
diffeomorphism `Φ : E → E₀ × I` with `p x = (q (Φ x).1, (Φ x).2)`. -/
theorem main :
    ∀ {EM : Type uEM} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
      {HM : Type uHM} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
      (M : Type uM) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace HM M] [IsManifold IM ∞ M]
      {EF : Type uEF} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
      {HF : Type uHF} [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF) [IF.Boundaryless]
      (F : Type uF) [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
      [ChartedSpace HF F] [IsManifold IF ∞ F]
      {EE : Type uEE} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
      {HE : Type uHE} [TopologicalSpace HE] (IE : ModelWithCorners ℝ EE HE)
      (E : Type uE) [TopologicalSpace E] [ChartedSpace HE E] [IsManifold IE ∞ E]
      (p : E → M × unitInterval),
      IsSmoothFiberBundle IE (IM.prod (𝓡∂ 1)) IF F p →
        ∃ (E₀ : Type uE) (_ : TopologicalSpace E₀) (_ : ChartedSpace (ModelProd HM HF) E₀)
          (_ : IsManifold (IM.prod IF) ∞ E₀) (q : E₀ → M),
          IsSmoothFiberBundle (IM.prod IF) IM IF F q ∧
          ∃ Φ : E ≃ₘ⟮IE, (IM.prod IF).prod (𝓡∂ 1)⟯ (E₀ × unitInterval),
            ∀ x : E, p x = (q (Φ x).1, (Φ x).2) := by
  sorry

end OMA.S_mo_426017

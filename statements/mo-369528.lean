import Mathlib

/-!
# Rigid non-algebraic compact Kähler manifolds

Source: https://mathoverflow.net/questions/369528
Asked by Tom (MathOverflow, 2020-08-19; CC BY-SA). Credit: @happyc0der

## The question

The famous Kodaira problem asks whether a compact Kähler manifold can always be deformed to a
projective manifold. In order to provide a counterexample, one way is trying to construct a
rigid compact Kähler manifold which is non-algebraic: then it can never be deformed to an
algebraic one, thus providing a counterexample to the Kodaira problem. Does anyone have such
an example?

The question has no answers and three comments. Jason Starr doubts that a counterexample is
known: Voisin's counterexamples to the Kodaira problem blow up products of complex tori along
special subvarieties (such as graphs of endomorphisms) and deform to families of complex tori,
none of them abelian varieties; perhaps for very special collections of endomorphisms the
complex torus with endomorphisms is rigid. The asker replies that he remembers such an
example being mentioned, and then quotes a paper of Huybrechts about Voisin's work: inspired
by Voisin's examples, Oguiso studies simply-connected compact Kähler manifolds of dimension
at least 4 which are not projective, but rigid (arXiv math/0312515).

## What `main` states

`main` asserts the affirmative answer: there is a compact connected complex manifold `X` that
admits a Kähler form, is rigid, and is not projective. A disproof of `main`, showing that no
such manifold exists, answers no.

The comments point to the affirmative answer. K. Oguiso, Bimeromorphic automorphism groups
of non-projective hyperkähler manifolds, a note inspired by C. T. McMullen,
https://arxiv.org/abs/math/0312515, Section 8: let `S` be a K3 surface of Picard number 0
with an automorphism `f` having a Siegel disk (McMullen). Blowing up `S × S` along smooth
centres over the intersection of the diagonal with the graph of `f⁻¹` until their proper
transforms are disjoint, and then blowing up these two proper transforms, gives a simply
connected non-projective compact Kähler manifold `Z` of complex dimension 4. Remark 8.2 there
shows that in every small deformation of `Z` all fibres are isomorphic to `Z`; Oguiso calls
`Z` analytically rigid. (His examples of dimension at least 6, products of `Z` with
hypersurfaces, are not rigid, by his Theorem 1.9; the rigid example is `Z` itself.) By the
result of Fischer and Grauert, a family of compact complex manifolds over a complex manifold
whose fibres are all biholomorphic is locally trivial, so `Z` is rigid in the sense used
here. Oguiso's introduction also says that Voisin's examples are analytically rigid in even
dimension.

## Modelling choices

* A complex manifold of dimension `n` is a Hausdorff space with an atlas modelled on
  `Cn n = Fin n → ℂ` whose transition maps are holomorphic (Mathlib's analytic manifold
  structure over `ℂ`, model without boundary). `X` is compact and connected: a compact complex
  manifold in the usual sense (second countable by compactness). Connectedness matters: the
  fibres of a complex analytic family are connected, so a disconnected `X` is the central fibre
  of no family and would satisfy `IsRigid` vacuously; a disjoint union of two non-algebraic
  complex tori would then witness `main` for a trivial reason.
* Kähler means admitting a Kähler form (`KahlerForm n X`): a real two-form, given by its
  coefficients in the charts `chartAt x`, smooth on the chart targets and compatible under
  pullback by the transition maps, which is closed (Mathlib's `extDeriv` vanishes in every
  chart), invariant under multiplication by `i` in both arguments (type (1,1)), and positive,
  meaning that its value on `(v, i v)` is positive for every nonzero `v`. The associated
  Riemannian metric is `g(v, w) = form(v, i w)`.
* Non-algebraic is read as not projective: `X` admits no holomorphic embedding into a complex
  projective space `ℙ ℂ (Cn (N + 1))`. Embeddings are given as in `IsProjectiveEmbedding`: an
  injective map which near every point is the class of a holomorphic nowhere zero map `s` to
  `Cn (N + 1)` whose derivative is injective modulo the line spanned by `s`; for compact `X`
  such an injective immersion is an embedding onto a closed complex submanifold. For compact
  Kähler manifolds, being algebraic in the wider sense (Moishezon, that is bimeromorphic to a
  projective manifold, or of maximal algebraic dimension) is equivalent to being projective, by
  Moishezon's work; the restatement on Left to Solve also reads non-algebraic as not projective.
* Rigid is Kodaira's notion (K. Kodaira, Complex Manifolds and Deformation of Complex
  Structures): every complex analytic family having `X` as a fibre is trivial near that fibre.
  - A complex analytic family over an open set `B ⊆ ℂ^m` (`IsAnalyticFamily π B`) is a
    Hausdorff complex manifold `𝒳` of dimension `n + m`, modelled on `Cn n × Cn m`, with a
    holomorphic map `π : 𝒳 → Cn m` onto `B` whose derivative is surjective everywhere
    (a submersion), which is proper over `B` (preimages of compact subsets of `B` are compact)
    and whose fibres are connected. Kodaira asks for compact connected fibres; for a surjective
    submersion with compact connected fibres properness is automatic (by Ehresmann's argument
    a compact fibre has a product neighbourhood, which by connectedness of the nearby fibres
    is a union of whole fibres), and properness makes `𝒳` second countable. Kodaira takes `B`
    connected; this makes no difference, since triviality is a local property near the given
    fibre.
  - `X` is the fibre over `t₀` (`IsCentralFibre ι π t₀`) when `ι : X → 𝒳` is an injective
    holomorphic immersion with image `π⁻¹(t₀)`; as `X` is compact and the fibre has dimension
    `n`, `ι` is then a biholomorphism onto the fibre.
  - The family is trivial near `t₀` (`IsTrivialNear X π t₀`) when for some open `Δ ∋ t₀` there
    are mutually inverse holomorphic maps `Φ : X × Δ → π⁻¹(Δ)` and `Ψ : π⁻¹(Δ) → X × Δ` with
    `π ∘ Φ` the projection to `Δ`, that is a biholomorphism `X × Δ ≅ π⁻¹(Δ)` over `Δ` (the
    maps are given on all of `X × Cn m` and `𝒳`, and constrained only on these sets). As in
    Kodaira's definition, `Φ` need not restrict to `ι` on `X × {t₀}`.
  - `IsRigid n X` quantifies over all base dimensions `m`, all such families (total spaces in
    `Type`) and all points `t₀ ∈ B` over which `X` is the fibre. This is what the restatement
    on Left to Solve calls every small deformation of the complex structure being trivial.
    Stronger standard notions imply it: infinitesimal rigidity `H¹(X, T_X) = 0` (Frölicher and
    Nijenhuis), and Oguiso's analytic rigidity (via Fischer and Grauert, as above). Bases are
    open subsets of `ℂ^m`, as in Kodaira's definition, not singular complex spaces.
* The complex dimension `n` of `X` is left free, as in the question.
-/

namespace OMA.S_mo_369528

open scoped Manifold ContDiff LinearAlgebra.Projectivization

/-- Complex coordinate space of dimension `m`. -/
abbrev Cn (m : ℕ) := Fin m → ℂ

/-- A Kähler form on a complex manifold modelled on `Cn m`, given by its coefficients in the
charts `chartAt x`: smooth real two-forms on the chart targets which agree under pullback by
the transition maps, are closed, are invariant under multiplication by `i` in both arguments
(type (1,1)), and are positive on every pair `(v, i v)` with `v` nonzero. -/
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

/-- An injective holomorphic immersion of a complex manifold modelled on `Cn d` into complex
projective `n`-space: near every point the map is the class of a holomorphic nowhere zero
lift `s` to `Cn (n + 1)`, and a tangent vector whose image under the derivative of `s` is a
multiple of the value of `s` is zero. -/
def IsProjectiveEmbedding {d n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Cn d) Y]
    (f : Y → ℙ ℂ (Cn (n + 1))) : Prop :=
  Function.Injective f ∧
    ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → Cn (n + 1),
      MDifferentiableOn 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn (n + 1)) s U ∧
      ∀ z ∈ U, ∃ hz : s z ≠ 0, f z = Projectivization.mk ℂ (s z) hz ∧
        ∀ (v : Cn d) (c : ℂ), c • s z = mfderiv 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn (n + 1)) s z v → v = 0

/-- A complex manifold modelled on `Cn n` is projective when it admits a holomorphic embedding
into some complex projective space. -/
def IsProjective (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Cn n) X] : Prop :=
  ∃ (N : ℕ) (f : X → ℙ ℂ (Cn (N + 1))), IsProjectiveEmbedding (d := n) f

/-- A complex analytic family of compact complex manifolds of dimension `n` over an open set
`B ⊆ Cn m`, in the sense of Kodaira: `π` is a holomorphic submersion from the total space onto
`B`, proper over `B`, with connected fibres. -/
structure IsAnalyticFamily {n m : ℕ} {𝒳 : Type} [TopologicalSpace 𝒳]
    [ChartedSpace (Cn n × Cn m) 𝒳] (π : 𝒳 → Cn m) (B : Set (Cn m)) : Prop where
  isOpen_base : IsOpen B
  range_eq : Set.range π = B
  holomorphic : MDifferentiable 𝓘(ℂ, Cn n × Cn m) 𝓘(ℂ, Cn m) π
  submersion : ∀ p : 𝒳, Function.Surjective (mfderiv 𝓘(ℂ, Cn n × Cn m) 𝓘(ℂ, Cn m) π p)
  proper : ∀ K ⊆ B, IsCompact K → IsCompact (π ⁻¹' K)
  connected_fibre : ∀ t ∈ B, IsConnected (π ⁻¹' {t})

/-- `ι` identifies `X` with the fibre of `π` over `t₀`: it is an injective holomorphic
immersion whose image is exactly that fibre. -/
def IsCentralFibre {n m : ℕ} {X 𝒳 : Type} [TopologicalSpace X] [ChartedSpace (Cn n) X]
    [TopologicalSpace 𝒳] [ChartedSpace (Cn n × Cn m) 𝒳]
    (ι : X → 𝒳) (π : 𝒳 → Cn m) (t₀ : Cn m) : Prop :=
  MDifferentiable 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n × Cn m) ι ∧ Function.Injective ι ∧
    (∀ x : X, Function.Injective (mfderiv 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n × Cn m) ι x)) ∧
    Set.range ι = π ⁻¹' {t₀}

/-- The family `π` is holomorphically trivial near `t₀`, with fibre `X`: over some open
neighbourhood `Δ` of `t₀`, the maps `Φ` and `Ψ` restrict to mutually inverse holomorphic maps
between `X × Δ` and `π⁻¹(Δ)` with `π ∘ Φ` the projection to `Δ`. -/
def IsTrivialNear {n m : ℕ} (X : Type) [TopologicalSpace X] [ChartedSpace (Cn n) X]
    {𝒳 : Type} [TopologicalSpace 𝒳] [ChartedSpace (Cn n × Cn m) 𝒳]
    (π : 𝒳 → Cn m) (t₀ : Cn m) : Prop :=
  ∃ Δ : Set (Cn m), IsOpen Δ ∧ t₀ ∈ Δ ∧
    ∃ (Φ : X × Cn m → 𝒳) (Ψ : 𝒳 → X × Cn m),
      MDifferentiableOn (𝓘(ℂ, Cn n).prod 𝓘(ℂ, Cn m)) 𝓘(ℂ, Cn n × Cn m) Φ (Set.univ ×ˢ Δ) ∧
      MDifferentiableOn 𝓘(ℂ, Cn n × Cn m) (𝓘(ℂ, Cn n).prod 𝓘(ℂ, Cn m)) Ψ (π ⁻¹' Δ) ∧
      (∀ p ∈ (Set.univ : Set X) ×ˢ Δ, π (Φ p) = p.2 ∧ Ψ (Φ p) = p) ∧
      (∀ q ∈ π ⁻¹' Δ, (Ψ q).2 ∈ Δ ∧ Φ (Ψ q) = q)

/-- Kodaira's rigidity: every complex analytic family having `X` as its fibre over a point
`t₀` of the base is trivial over a neighbourhood of `t₀`. -/
def IsRigid (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Cn n) X] : Prop :=
  ∀ (m : ℕ) (𝒳 : Type) [TopologicalSpace 𝒳] [T2Space 𝒳] [ChartedSpace (Cn n × Cn m) 𝒳]
    [IsManifold 𝓘(ℂ, Cn n × Cn m) ω 𝒳] (π : 𝒳 → Cn m) (B : Set (Cn m)) (t₀ : Cn m)
    (ι : X → 𝒳), IsAnalyticFamily (n := n) π B → t₀ ∈ B → IsCentralFibre (n := n) ι π t₀ →
      IsTrivialNear (n := n) X π t₀

/-- There is a rigid compact Kähler manifold that is not projective (affirmative answer). -/
theorem main :
    ∃ (n : ℕ) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (_ : ChartedSpace (Cn n) X) (_ : IsManifold 𝓘(ℂ, Cn n) ω X),
      Nonempty (KahlerForm n X) ∧ IsRigid n X ∧ ¬ IsProjective n X := by
  sorry

end OMA.S_mo_369528

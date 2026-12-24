import Mathlib

/-!
# Principal bundle: a criterion

Source: https://mathoverflow.net/questions/265572
Credit: @happyc0der

## The question (MathOverflow 265572, asked 2017-03-26 by HLC)

The asker refers to page 300 of Okonek, Schneider and Spindler, Vector Bundles on Complex
Projective Spaces (1988). Let G = GL_n(ℂ) act holomorphically and freely on a complex manifold
X, and define γ : X × G → X × X by sending (x, g) to (x, g x). Given that γ is an isomorphism
onto a closed analytic subspace of X × X: why is X/G also a complex manifold, and why is
X → X/G a G-principal bundle (in the complex analytic category)? The asker cites H. Holmann,
Komplexe Räume mit komplexen Transformationsgruppen (Math. Ann. 150, 1963) and Quotienten
komplexer Räume (Math. Ann. 142, 1961), and remarks that the condition on the image of γ is
there to make X/G Hausdorff.

There are no answers. In a comment, nfdc23 points to Bourbaki, Lie Groups and Lie Algebras,
Chapter III, section 1.5, Propositions 10 and 13, for such actions of any real or complex Lie
group, and to Serre, Lie Groups and Lie Algebras (LNM 1500), Part II, Chapter III, section 12.
Another comment, by Mee Seong Im, cites Debarre, Complex Tori and Abelian Varieties, page 75,
and argues from freeness of the action alone (freeness alone does not suffice in general; see
the example at the end).

## What `main` states

The source asks why a stated fact holds, so `main` asserts the fact: under the hypotheses, the
orbit space X/G with the quotient topology carries a complex manifold structure (Hausdorff,
second countable, modelled on ℂ^m for some m) for which the projection X → X/G is a holomorphic
principal G-bundle. A disproof of `main` would show that the fact is false.

## Modelling choices

* G = GL_n(ℂ) is `GLn n`, the group of units of the complex Banach algebra `EndCn n` of
  ℂ-linear endomorphisms of `Cn n = EuclideanSpace ℂ (Fin n)`, that is of n × n complex
  matrices. Mathlib makes it a complex Lie group modelled on `EndCn n` (one chart, the inclusion
  of the open set of invertible elements), which is GL_n(ℂ) with its usual complex structure.
  Every n is allowed, including n = 0, where G is the trivial group.
* A complex manifold is a Hausdorff, second countable topological space with a holomorphic atlas
  modelled on a finite-dimensional complex normed space `E`: `ChartedSpace E X` and
  `IsManifold 𝓘(ℂ, E) ω X`. With scalar field ℂ, `ω` means complex analytic, that is
  holomorphic, for transition maps and for maps. As usual for Mathlib manifolds, one model
  space means that X has pure dimension dim E. Hausdorffness and second countability are the
  usual conventions; they are assumed for X and concluded for X/G.
* The action is holomorphic: `ContMDiffSMul 𝓘(ℂ, EndCn n) 𝓘(ℂ, E) ω (GLn n) X` says that the
  action map G × X → X, (g, x) ↦ g • x, is holomorphic. It is free: g • x = x implies g = 1.
* γ is `gamma n X`, (x, g) ↦ (x, g • x). That γ is an isomorphism onto a closed analytic
  subspace of X × X is stated as `Manifold.IsSmoothEmbedding (𝓘(ℂ, E).prod 𝓘(ℂ, EndCn n))
  (𝓘(ℂ, E).prod 𝓘(ℂ, E)) ω (gamma n X)` together with `IsClosed (Set.range (gamma n X))`, so γ
  is a closed holomorphic embedding. The two readings agree: a closed complex subspace of the
  manifold X × X that is isomorphic to the manifold X × G is reduced and smooth, hence a closed
  complex submanifold, so γ is a holomorphic immersion and a homeomorphism onto a closed set;
  conversely the image of such a map is a closed complex submanifold (with its reduced
  structure) and γ is a biholomorphism onto it. Mathlib's `IsSmoothEmbedding I J ω f` asks that
  f be a topological embedding and an immersion: near each point there are holomorphic charts in
  which f reads u ↦ L (u, 0) for a linear isomorphism L from the product of the source model
  with a complement space (one complement for all points) onto the target model; in finite
  dimensions this is the same as injectivity of the complex differential. Freeness follows from
  injectivity of γ but is kept, as in the source.
* X/G is `Orbits n X`, Mathlib's `MulAction.orbitRel.Quotient (GLn n) X`, the set of G-orbits,
  with Mathlib's quotient topology, and `proj n X` sends a point to its orbit. The source writes
  X/G for this orbit space of a left action.
* The complex structure on X/G is existential: some `ChartedSpace (Cn m) (Orbits n X)` with
  `IsManifold 𝓘(ℂ, Cn m) ω`, whose charts are partial homeomorphisms for the quotient topology.
  The dimension m is existential (it is dim E - n² when X is nonempty). Every finite-dimensional
  complex normed space is isomorphic to some ℂ^m, so modelling X/G on `Cn m` loses nothing.
* `IsHolPrincipalBundle n E X (Cn m)` says that X → X/G is a holomorphic principal G-bundle for
  that structure: every point of X/G lies in the base set U of a local trivialization `e`
  (Mathlib's `Bundle.Trivialization (GLn n) (proj n X)`, a homeomorphism from π⁻¹ U onto U × G
  whose first component is π) which is biholomorphic (holomorphic on π⁻¹ U, with holomorphic
  inverse on U × G) and G-equivariant: the second component of e (g • x) is g times the second
  component of e x, so G acts on U × G by left multiplication on the second factor (G acts on X
  from the left). Holomorphy and surjectivity of π follow. With the free holomorphic action this
  is the usual definition of a holomorphic principal G-bundle.

## Lean controls (scratch files, not part of this statement)

* For every n, including n = 0, all hypotheses of `main`, instance arguments included, hold for
  X = GL_n(ℂ) acting on itself by left multiplication (E = `EndCn n`). There γ is a
  biholomorphism of G × G onto itself; its immersion property was proved with the chart of
  G × G transported by γ, its embedding property from the inverse (x, y) ↦ (x, y x⁻¹), and its
  image is everything.
* For the same X the conclusion of `main` was proved in full: X/G is a point, with the chart onto
  ℂ⁰ (m = 0), and the global trivialization x ↦ (π x, x) satisfies `IsHolPrincipalBundle`.
* The topology on `Orbits n X` is definitionally the quotient topology coinduced by `proj n X`,
  and the class `ContMDiffSMul` unfolds to holomorphy of the action map on
  `GLn n × X` for the product model `𝓘(ℂ, EndCn n).prod 𝓘(ℂ, E)`.
* aesop, simp, tauto, trivial, simp_all and grind all fail on `main`.

## Background (not from the source and not checked in Lean)

A closed embedding is proper, so the hypotheses make the action free and proper, and the
holomorphic quotient manifold theorem (holomorphic slices through the holomorphic inverse
function theorem) gives the complex structure on X/G and holomorphic local trivializations. The
asker locates the result in Holmann's papers, and the Bourbaki reference of the comment treats
such actions of real and complex Lie groups. So `main` is expected to be true. The closedness of
the image of γ cannot be dropped: for ℂ* = GL_1(ℂ) acting on ℂ² minus the origin by
t (z, w) = (t z, t⁻¹ w), the action is free and holomorphic and γ is a holomorphic embedding, but
its image is not closed and the orbit space is not Hausdorff (the orbits z = 0 and w = 0 cannot
be separated).
-/

namespace OMA.S_mo_265572

open scoped Manifold ContDiff

universe uE uX

/-- The complex vector space `ℂⁿ`. -/
abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The complex Banach algebra `End(ℂⁿ)`, that is `n × n` complex matrices. -/
abbrev EndCn (n : ℕ) := Cn n →L[ℂ] Cn n

/-- `GL_n(ℂ)`, the units of `End(ℂⁿ)`; Mathlib makes it a complex Lie group modelled on
`End(ℂⁿ)`. -/
abbrev GLn (n : ℕ) := (EndCn n)ˣ

/-- The orbit space `X/G` of an action of `G = GL_n(ℂ)` on `X`, with the quotient topology. -/
abbrev Orbits (n : ℕ) (X : Type*) [MulAction (GLn n) X] :=
  MulAction.orbitRel.Quotient (GLn n) X

/-- The projection `π : X → X/G` sending a point to its orbit. -/
noncomputable def proj (n : ℕ) (X : Type*) [MulAction (GLn n) X] : X → Orbits n X :=
  Quotient.mk _

/-- The map `γ : X × G → X × X`, `(x, g) ↦ (x, g x)`. -/
def gamma (n : ℕ) (X : Type*) [MulAction (GLn n) X] : X × GLn n → X × X :=
  fun p => (p.1, p.2 • p.1)

/-- `π : X → X/G` is a holomorphic principal `G`-bundle for the complex structure on `X/G` given
by the charted space instance (modelled on `F`), where `X` is modelled on `E`: every point of
`X/G` lies in the base set `U` of a local trivialization `e` of `π` (a homeomorphism from
`π⁻¹ U` onto `U × G` whose first component is `π`) which is biholomorphic, holomorphic on
`π⁻¹ U` with holomorphic inverse on `U × G`, and `G`-equivariant for left multiplication on the
second factor: `(e (g • x)).2 = g * (e x).2`. -/
def IsHolPrincipalBundle (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X] [MulAction (GLn n) X]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F (Orbits n X)] : Prop :=
  ∀ q : Orbits n X, ∃ e : Bundle.Trivialization (GLn n) (proj n X), q ∈ e.baseSet ∧
    ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, F).prod 𝓘(ℂ, EndCn n)) ω e e.source ∧
    ContMDiffOn (𝓘(ℂ, F).prod 𝓘(ℂ, EndCn n)) 𝓘(ℂ, E) ω e.toOpenPartialHomeomorph.symm e.target ∧
    ∀ x ∈ e.source, ∀ g : GLn n, (e (g • x)).2 = g * (e x).2

/-- MathOverflow 265572: let `G = GL_n(ℂ)` act holomorphically and freely on a complex manifold
`X` such that `γ : X × G → X × X`, `(x, g) ↦ (x, g x)`, is a closed holomorphic embedding (an
isomorphism onto a closed analytic subspace of `X × X`). Then the orbit space `X/G`, with the
quotient topology, carries a complex manifold structure for which `X → X/G` is a holomorphic
principal `G`-bundle. -/
theorem main : ∀ (n : ℕ) (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (X : Type uX) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [MulAction (GLn n) X] [ContMDiffSMul 𝓘(ℂ, EndCn n) 𝓘(ℂ, E) ω (GLn n) X],
    (∀ (g : GLn n) (x : X), g • x = x → g = 1) →
    Manifold.IsSmoothEmbedding (𝓘(ℂ, E).prod 𝓘(ℂ, EndCn n)) (𝓘(ℂ, E).prod 𝓘(ℂ, E)) ω
      (gamma n X) →
    IsClosed (Set.range (gamma n X)) →
    ∃ (m : ℕ) (_ : ChartedSpace (Cn m) (Orbits n X)),
      IsManifold 𝓘(ℂ, Cn m) ω (Orbits n X) ∧ T2Space (Orbits n X) ∧
      SecondCountableTopology (Orbits n X) ∧ IsHolPrincipalBundle n E X (Cn m) := by
  sorry

end OMA.S_mo_265572

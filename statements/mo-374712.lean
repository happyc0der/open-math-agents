import Mathlib

/-!
# Normal singularities homeomorphic to a smooth space

Source: https://mathoverflow.net/questions/374712, asked by Giulio.

The question: I am looking for examples of normal complex spaces X which locally
around a singular point are homeomorphic to a smooth complex manifold. The only
example I know is a curve with a cusp, but this is of course not normal.

The request for examples is stated as the existence claim behind it: there is a
normal complex space X with a singular point x such that some neighbourhood of x
in X is homeomorphic to a complex manifold. `main` asserts that such an X exists;
a disproof of `main` would show that there is none. There is no posted answer. In
the comments Donu Arapura points to Brieskorn, Examples of singular normal complex
spaces which are topological manifolds (Proc. Nat. Acad. Sci. 1966), abx recalls
Brieskorn's hypersurfaces z₁³ + z₂² + ⋯ + z₂ₙ² = 0 in ℂ²ⁿ (n ≥ 2; n = 1 is the
cusp), and Chris points to Milnor's Singular points of complex hypersurfaces and
notes that isolated singular points of hypersurfaces of dimension at least 2 are
normal.

Modelling choices.

* Local model. Mathlib has no complex analytic spaces. Every complex space is
  locally isomorphic to a closed complex subspace of an open set D ⊆ ℂᴺ cut out
  by finitely many holomorphic functions on D. A normal complex space is reduced,
  so near each point its structure sheaf is the sheaf of restrictions of ambient
  holomorphic functions to the zero set (the reduced structure). Conversely such
  a zero set with its reduced structure is itself a complex space, and all three
  conditions below are local. So `main` quantifies over N, k, an open D ⊆ ℂᴺ and
  functions f₁, …, f_k analytic on D, and takes X to be the zero set
  V = `zeroLocus D f` with the subspace topology of ℂᴺ = `Fin N → ℂ`.
* Local rings. `analyticLocalRing V y` is the ring of germs at y, along V (for
  the filter 𝓝[V] y), of ambient functions analytic at y. Restriction maps the
  germs at y of holomorphic functions on ℂᴺ onto it, with kernel the germs
  vanishing on V near y, so it is the local ring of the reduced space V at y.
  This is the construction of the merged statement mo-470937.
* Normal. X is normal when every local ring is an integrally closed domain:
  `NormalAt V y` for every y ∈ V, with Mathlib's `IsDomain` and
  `IsIntegrallyClosed` (integral closure in the fraction field).
* Singular point. A point of a reduced complex space is regular (its local ring
  is a regular local ring) when the space is a complex manifold near it; for
  V ⊆ ℂᴺ this means that V is a complex submanifold of ℂᴺ near x. By the
  implicit function theorem this is
  `SmoothPointAt V x`: on a neighbourhood W of x, V ∩ W is the zero set in W of
  a map g : ℂᴺ → ℂᵐ analytic on W whose derivative at x is surjective. The
  singular point x is a point of V where this fails.
* Homeomorphic to a manifold. A neighbourhood of x homeomorphic to a complex
  manifold of dimension d contains one homeomorphic to a ball, hence to ℂᵈ, and
  ℂᵈ is a complex manifold; so we ask for an ambient neighbourhood U of x and
  some d with V ∩ U homeomorphic to ℂᵈ = `Fin d → ℂ`. The dimension d is left
  free (by invariance of domain it is the complex dimension of V at x).
* Not included: no restriction to hypersurfaces or algebraic sets, and no
  particular example, since the question asks for examples and the statement
  asks whether one exists. The asker's cusp z₁³ = z₂² in ℂ² is singular at 0
  and has a neighbourhood of 0 homeomorphic to ℂ, but its local ring at 0 is
  not integrally closed, so the normality condition excludes it, as the
  question says.
-/

namespace OMA.S_mo_374712

open Filter Set
open scoped Topology

/-- Complex affine space ℂᴺ. -/
abbrev ComplexSpace (N : ℕ) := Fin N → ℂ

/-- The common zero set in D of the functions f i. -/
def zeroLocus {N k : ℕ} (D : Set (ComplexSpace N)) (f : Fin k → ComplexSpace N → ℂ) :
    Set (ComplexSpace N) :=
  {z | z ∈ D ∧ ∀ i, f i z = 0}

/-- The local ring at y of V with its reduced structure: germs at y along V of
ambient functions analytic at y. -/
def analyticLocalRing {N : ℕ} (V : Set (ComplexSpace N)) (y : ComplexSpace N) :
    Subring (Germ (𝓝[V] y) ℂ) where
  carrier := {γ | ∃ g : ComplexSpace N → ℂ, AnalyticAt ℂ g y ∧ ↑g = γ}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

/-- V is normal at y: its local ring at y is an integrally closed domain. -/
def NormalAt {N : ℕ} (V : Set (ComplexSpace N)) (y : ComplexSpace N) : Prop :=
  IsDomain (analyticLocalRing V y) ∧ IsIntegrallyClosed (analyticLocalRing V y)

/-- V is a complex submanifold of ℂᴺ near x: near x it is the zero set of an
analytic map to some ℂᵐ whose derivative at x is surjective. -/
def SmoothPointAt {N : ℕ} (V : Set (ComplexSpace N)) (x : ComplexSpace N) : Prop :=
  ∃ W ∈ 𝓝 x, ∃ (m : ℕ) (g : ComplexSpace N → ComplexSpace m),
    AnalyticOnNhd ℂ g W ∧ V ∩ W = {z ∈ W | g z = 0} ∧
      Function.Surjective (fderiv ℂ g x)

/-- There is a normal complex space (in a local model: a zero set V of finitely
many holomorphic functions on an open subset of ℂᴺ, normal at each of its points)
with a singular point x such that some neighbourhood of x in V is homeomorphic
to ℂᵈ for some d. -/
theorem main :
    ∃ (N k : ℕ) (D : Set (ComplexSpace N)) (f : Fin k → ComplexSpace N → ℂ),
      IsOpen D ∧ (∀ i, AnalyticOnNhd ℂ (f i) D) ∧
      (∀ y ∈ zeroLocus D f, NormalAt (zeroLocus D f) y) ∧
      ∃ x ∈ zeroLocus D f, ¬ SmoothPointAt (zeroLocus D f) x ∧
        ∃ U ∈ 𝓝 x, ∃ d : ℕ, Nonempty (↥(zeroLocus D f ∩ U) ≃ₜ ComplexSpace d) := by
  sorry

end OMA.S_mo_374712

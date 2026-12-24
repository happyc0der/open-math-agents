import Mathlib

/-!
# Topological and smooth circle bundles

Source: https://mathoverflow.net/questions/433172 (asked by user1568940, CC BY-SA).
Credit: @happyc0der

The source: Let M be a closed C^∞-manifold. Suppose that the underlying topological space of
M has a topological circle bundle structure S^1 ↪ M → B. Does M admit a C^∞-circle bundle
structure? If this is not true in general, what about the case that C^∞-structure of M is
coming from a complex structure or even Kähler manifold?

`main` asserts the negative answer to the first (general) question: it is not true that every
closed smooth manifold whose underlying topological space is the total space of a topological
circle bundle is, with its given smooth structure, the total space of a smooth circle bundle.
A proof of `main` answers no; a disproof of `main` answers yes.

Reading choices:
* A closed C^∞-manifold of dimension `n` is a type `M` with a charted space structure modelled
  on `EuclideanSpace ℝ (Fin n)` and `IsManifold (𝓡 n) ∞ M` (smooth, model without boundary),
  which is Hausdorff and compact. Second countability follows from compactness, so it is not
  assumed. The dimension `n` is arbitrary. These instances are the given smooth structure of
  `M`, and the conclusion is about that structure.
* A topological circle bundle structure S^1 ↪ M → B is a topological space `B` and a map
  `p : M → B` such that every point of `B` lies in the base set of some
  `Bundle.Trivialization Circle p`: a homeomorphism from `p⁻¹ U` onto `U × S^1`, with `U`
  open in `B`, that commutes with the projections to `U`. This is a locally trivial fibre
  bundle with fibre S^1 in the category of topological spaces. The source puts no condition
  on `B`, so `B` is an arbitrary topological space (the expected counterexample under Status
  has `B = CP^3`, a manifold, so the answer does not depend on this choice). Continuity and
  surjectivity of `p` follow from the trivializations. S^1 is Mathlib's `Circle`, the unit
  circle in ℂ.
* A C^∞-circle bundle structure on `M` is a smooth manifold `B'` (Hausdorff, second
  countable, modelled on `EuclideanSpace ℝ (Fin k)` for some `k`, C^∞, without boundary)
  and a map `p' : M → B'` such that every point of `B'` lies in the base set of a
  trivialization that is C^∞ with C^∞ inverse. So the trivialization is a diffeomorphism from
  `p'⁻¹ U` onto `U × S^1` for the given smooth structure of `M`, the product structure on
  `B' × S^1` and the standard smooth structure of `Circle`. Smoothness of `p'` follows.
  Neither `B'` nor `p'` has to be related to `B` and `p`.
* These requirements on `B'` lose nothing. `B'` is compact as the image of `M`. It is
  Hausdorff by the tube lemma applied to the compact fibres, and it is second countable as a
  compact locally Euclidean space. It has no boundary because `M` has none. A single model
  dimension is no restriction since `M` has pure dimension `n`, which forces `k = n - 1`
  when `M` is nonempty.
* Circle bundle means fibre bundle with fibre S^1, not principal U(1)-bundle. The expected
  answer (see Status) is the same under the principal reading.
* All types are in `Type`. This loses nothing, since each base is the image of the
  projection, hence in bijection with a quotient of `M`.

Not stated here: the follow-up questions for `M` whose smooth structure comes from a complex
structure, or from a Kähler structure (Mathlib has no Kähler manifolds). The source asks them
only if the general answer is no.

Status (not part of the statement): the question has no answers on MathOverflow. In the
comments, mme points to exotic 7-spheres. Such a sphere is homeomorphic to S^7, so the Hopf
fibration makes it topologically a circle bundle over CP^3. After a correction, mme argues
that no exotic 7-sphere has a free smooth circle action whose quotient is homeomorphic to
CP^3; this alone does not exclude smooth circle bundles over other bases. The general
negative answer would follow from the work of Montgomery and Yang (Trans. Amer. Math. Soc.
122, 1966, and sequels) showing that only some homotopy 7-spheres admit a free smooth circle
action. A base of a circle bundle whose total space is a homotopy 7-sphere is simply
connected, and a smooth circle bundle over a simply connected base reduces to a principal
circle bundle, whose total space has a free smooth circle action.
-/

namespace OMA.S_mo_433172

open Bundle
open scoped Manifold ContDiff

/-- The topological space `M` is the total space of a topological fibre bundle with fibre
the circle over some topological space `B`: every point of `B` has an open neighbourhood `U`
with a homeomorphism from the preimage of `U` onto `U × Circle` over `U`. -/
def HasTopCircleBundle (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (p : M → B),
    ∀ b : B, ∃ e : Trivialization Circle p, b ∈ e.baseSet

/-- The smooth manifold `M`, with its given smooth structure, is the total space of a smooth
fibre bundle with fibre the circle over some smooth manifold `B` (Hausdorff, second countable,
of some dimension `k`, without boundary): every point of `B` has an open neighbourhood `U`
with a diffeomorphism from the preimage of `U` onto `U × Circle` over `U`. -/
def HasSmoothCircleBundle (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  ∃ (k : ℕ) (B : Type) (_ : TopologicalSpace B) (_ : T2Space B)
    (_ : SecondCountableTopology B) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) B)
    (_ : IsManifold (𝓡 k) ∞ B) (p : M → B),
    ∀ b : B, ∃ e : Trivialization Circle p, b ∈ e.baseSet ∧
      ContMDiffOn (𝓡 n) ((𝓡 k).prod (𝓡 1)) ∞ e e.source ∧
      ContMDiffOn ((𝓡 k).prod (𝓡 1)) (𝓡 n) ∞ e.toOpenPartialHomeomorph.symm e.target

/-- Negative answer to the general question: not every closed (compact, Hausdorff,
boundaryless) smooth manifold whose underlying topological space is the total space of a
topological circle bundle is, with its given smooth structure, the total space of a smooth
circle bundle over some smooth manifold. -/
theorem main :
    ¬ (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
        HasTopCircleBundle M → HasSmoothCircleBundle n M) := by
  sorry

end OMA.S_mo_433172

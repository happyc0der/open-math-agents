import Mathlib

/-!
# A neighbourhood of a 2-disc in ℝ⁴ that tapers off towards the boundary

Source: https://mathoverflow.net/questions/429634 (M. Winter, 2 September 2022, CC BY-SA)

Source claim, quoted (the asker's quotation marks around the word neighborhood are written
here as single quotes, and the reference marks are dropped):

  I am given a PL 2-disc D ⊂ ℝ⁴ (everything PL from here on) and I need a 'neighborhood'
  N ≃ B⁴ (PL-homeomorphic to a 4-ball) so that ∂N ∩ D = ∂D. If I got this right, then since
  D is collapsible a regular neighborhood will be a 4-ball; but unfortunately it contains ∂D
  in its interior. Question: Can one tweak the theory of regular neighborhoods to give the
  desired neighborhood?

The asker hopes for a positive answer. The only answer (score 2) proposes a candidate without
proof: take a triangulation of ℝ⁴ containing D as a subcomplex, subdivide it barycentrically
twice, and take the closure of the simplices that meet the interior of D. The asker replies
that no standard tool shows this is a 4-ball, since D could be weird at the boundary. The
question is unresolved on the page.

`main` asserts the positive answer: for every PL 2-disc D ⊂ ℝ⁴ there is a PL 4-ball N ⊂ ℝ⁴
with D ⊆ N and ∂N ∩ D = ∂D. A disproof of `main` (a PL 2-disc in ℝ⁴ for which no such N
exists) answers the question negatively.

## Modelling choices

* ℝ⁴ is `EuclideanSpace ℝ (Fin 4)`. Its metric plays no role in the definitions.
* The model k-simplex Δᵏ is `stdSimplex ℝ (Fin (k + 1))`, in barycentric coordinates
  `Fin (k + 1) → ℝ`. Its boundary ∂Δᵏ is the set of its points with some coordinate zero,
  that is, the union of its proper faces.
* A map on Δᵏ is PL when it agrees with an affine map on each member of a finite family of
  convex polytopes (convex hulls of finite sets) whose union is exactly Δᵏ. This is equivalent
  to the usual definition (affine on every simplex of some triangulation of Δᵏ), since such a
  cover can be refined to a triangulation. Continuity on Δᵏ follows, as the pieces form a
  finite closed cover.
* A PL embedding of Δᵏ is a PL map that is injective on Δᵏ. On a compact polyhedron an
  injective PL map is a PL homeomorphism onto its image, so these are exactly the PL
  homeomorphisms of Δᵏ onto subpolyhedra of ℝ⁴.
* A PL 2-disc is D = f(Δ²) for a PL embedding f of Δ², with boundary circle ∂D = f(∂Δ²).
  Every subpolyhedron of ℝ⁴ that is PL homeomorphic to a 2-disc arises this way. D is not
  assumed to be locally flat.
* A PL 4-ball is N = g(Δ⁴) for a PL embedding g of Δ⁴, and ∂N is its boundary sphere g(∂Δ⁴).
  By invariance of domain g(∂Δ⁴) is also the frontier of N in ℝ⁴, so the frontier could be
  used instead; the two readings agree.
* The asker's 'neighborhood' (in quotation marks in the source) is read as: N contains D, and
  ∂N ∩ D = ∂D. Together these force the interior of D into the interior of N, so N is a
  neighbourhood of every point of D off ∂D and tapers off towards ∂D, which lies on ∂N;
  this is why the word is in quotation marks.
* No smallness condition on N is imposed, since the source imposes none.
* Not part of `main`: the method question (whether regular neighbourhood theory can be
  adapted) and the asker's second, vaguer approach (pushing the non-locally-flat points of D
  to the boundary and using a PL tubular neighbourhood int(D) × B² of the interior of D).

Sanity checks made while writing this file (not part of the statement): for the flat triangle
f(x) = (x₁/2, x₂/2, 1/4, 1/4) the corner 4-simplex g(z) = (z₁, z₂, z₃, z₄) satisfies the
conclusion of `main`; for the triangle f(x) = (x₁, x₂, 0, 0), a 2-face of that 4-simplex, the
same ball contains D but the boundary condition fails; a constant map is not a PL embedding.
-/

namespace OMA.S_mo_429634

/-- Euclidean four-space ℝ⁴. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Barycentric coordinates for the model k-simplex. -/
abbrev Coords (k : ℕ) := Fin (k + 1) → ℝ

/-- The model k-simplex Δᵏ: the points with nonnegative coordinates summing to one. -/
abbrev simplex (k : ℕ) : Set (Coords k) := stdSimplex ℝ (Fin (k + 1))

/-- The boundary ∂Δᵏ of the model k-simplex: its points with some barycentric coordinate
equal to zero. -/
def simplexBoundary (k : ℕ) : Set (Coords k) :=
  {x ∈ simplex k | ∃ i, x i = 0}

/-- `f` is PL on Δᵏ: it agrees with an affine map on each of finitely many convex polytopes
whose union is exactly Δᵏ. -/
def IsPLOnSimplex (k : ℕ) (f : Coords k → R4) : Prop :=
  ∃ (n : ℕ) (V : Fin n → Finset (Coords k)) (A : Fin n → Coords k →ᵃ[ℝ] R4),
    (⋃ i, convexHull ℝ (V i : Set (Coords k))) = simplex k ∧
    ∀ i, Set.EqOn f (A i) (convexHull ℝ (V i : Set (Coords k)))

/-- `f` is a PL embedding of Δᵏ in ℝ⁴: PL on Δᵏ and injective on Δᵏ. -/
def IsPLEmbedding (k : ℕ) (f : Coords k → R4) : Prop :=
  IsPLOnSimplex k f ∧ Set.InjOn f (simplex k)

/-- For every PL 2-disc D = f(Δ²) in ℝ⁴ there is a PL 4-ball N = g(Δ⁴) in ℝ⁴ that contains D
and whose boundary sphere g(∂Δ⁴) meets D exactly in the boundary circle f(∂Δ²). -/
theorem main :
    ∀ f : Coords 2 → R4, IsPLEmbedding 2 f →
      ∃ g : Coords 4 → R4, IsPLEmbedding 4 g ∧
        f '' simplex 2 ⊆ g '' simplex 4 ∧
        g '' simplexBoundary 4 ∩ f '' simplex 2 = f '' simplexBoundary 2 := by
  sorry

end OMA.S_mo_429634

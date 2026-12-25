import Mathlib

/-!
# Kawamata BPF applied to a semi-positive line bundle using Demailly's holomorphic Morse inequalities

Source: https://mathoverflow.net/questions/441529 (asked by Misha Verbitsky on 2023-02-24,
last edited 2023-03-13).
Credit: @happyc0der

The question. Let M be a compact complex manifold equipped with a line bundle L which has
curvature which is non-negative and strictly positive outside of a measure zero set Z.
[...] I want to show that if M is projective, L is semi-ample, that is, base point free.
The site states it as: Let M be a projective manifold and L a holomorphic line bundle on M
with a metric whose curvature is non-negative everywhere and strictly positive outside a set
Z of measure zero. Is L semi-ample, i.e. is some power L^m, m ≥ 1, base point free?

Status. The post has no answers. The asker's argument applied Kawamata's base point free
theorem assuming only that L^a ⊗ K_M^(-1) is big. A comment by YangMills (2023-02-26) points
out that the theorem needs it to be big and nef, and the asker then edited the question to
say that his argument becomes invalid unless Z is very special. The same comment proposes a
possible counterexample, which it calls Mumford's example: Example 4.3 of T. Koike,
arXiv:1312.6402 (Zariski's example, with Mumford's generalization of it). There X is the
blow-up of P^2 at twelve general points of a smooth cubic C, H is the pullback of a line, D is
the strict transform of C and L = O_X(H + D). This L is nef and big but not semi-ample, and
Koike (Theorem 1.1 of v2) shows that it carries a smooth Hermitian metric with semipositive
curvature (the abstract on the arXiv listing page still says continuous; the abstract and
Theorem 1.1 in the v2 PDF say smooth). The comment expects the curvature of that metric to be strictly positive off a
measure zero set; the thread does not check this. A second comment by YangMills the same day
clarifies that in that example the line bundle is not semi-ample (not merely not base point
free). A later comment (2023-03-04) only concerns the numbering of the theorem in Kawamata's
paper. For context: a line bundle as in the question is nef (semipositive curvature) and big
(its curvature is positive on a set of positive measure, by Demailly's inequality quoted in
the question), so the question asks whether this curvature condition forces a nef and big
line bundle on a projective manifold to be semi-ample.

Direction. The theorem main asserts the answer yes: every such L is semi-ample. A disproof of
main, that is, a projective manifold with such a line bundle and metric that is not
semi-ample, answers the question no. The comment above suggests that no is the expected
answer.

Modelling choices.
- M is a compact Hausdorff space with a holomorphic atlas modelled on Cn n = Fin n → ℂ
  (Mathlib's complex analytic manifold structure, without boundary), of any complex
  dimension n. Connectedness is not assumed: L is semi-ample if and only if its restriction
  to each of the finitely many connected components is (use a common multiple of the
  exponents). In dimension 0 every line bundle is semi-ample.
- Projective: as in the statement written for mo-316819 (identical definition), there is an
  injective holomorphic immersion f of M into CP^N = ℙ ℂ (Fin (N + 1) → ℂ): near every point
  f is the class of a holomorphic nowhere zero lift s whose derivative is injective modulo the
  line spanned by s. For compact M this is exactly a holomorphic embedding onto a closed
  complex submanifold.
- A holomorphic line bundle is given by an open cover (U i) indexed by a type ι and nowhere
  vanishing holomorphic transition functions g i j on U i ∩ U j satisfying the cocycle
  identity g i j * g j k = g i k on triple overlaps. The local frame e j over U j equals
  g i j times e i on U i ∩ U j. Every holomorphic line bundle has such a presentation.
- A global holomorphic section of the m-th tensor power L^m is a family of functions f i,
  holomorphic on U i, with f i = (g i j)^m * f j on U i ∩ U j (the coefficients of the section
  in the frames e i^m). Semi-ample is the source's own word: for some m ≥ 1, at every point
  some global section of L^m does not vanish, that is, L^m is base point free (its global
  sections have no common zero). The gloss that is, base point free in the question is read
  with a power, as in the asker's own statement of Kawamata's theorem (Then L is semiample,
  in his versions of 2023-02-24 and 2023-02-26; another user later reworded it, first to
  L is base point free and then to there exists some m such that mL is base point free) and
  as in the site statement. The literal reading with m = 1 would make the question trivially
  false: on an elliptic curve the degree 1 bundle O(p) is ample, so it has a smooth metric of
  positive curvature (Z empty), but its global sections are the multiples of one section,
  which vanishes at p.
- A smooth Hermitian metric is given by the squared norms h i = |e i|^2 of the frames:
  positive functions on U i, smooth (C^∞ over ℝ) in every chart chartAt x, with
  h j = |g i j|^2 * h i on overlaps. The question speaks of the curvature of the metric as a
  form, as in Demailly's setting that it quotes, so the metric is taken smooth; the metric in
  Koike's example is smooth.
- Curvature. In the frame e i the Chern curvature form is i Θ = i ∂∂̄ φ with the local weight
  φ = -log h i. A real (1,1)-form i Σ a_jk dz_j ∧ dz̄_k is non-negative (positive) at a point
  when the Hermitian form Σ a_jk v_j conj(v_k) is positive semidefinite (definite). For a C^2
  real function φ on Cn n, levi4 φ z v = D²φ(z)(v, v) + D²φ(z)(i v, i v) equals
  4 Σ ∂²φ/∂z_j∂z̄_k (z) v_j conj(v_k), four times the Levi form. So the curvature is
  non-negative everywhere when levi4 of -log h i, written in the chart chartAt x, is ≥ 0 at
  every point of U i in the chart domain, for every v; it is strictly positive at p when
  levi4 is > 0 at p for every v ≠ 0, for every frame and chart around p. These conditions do
  not depend on the frame (log |g i j|^2 is pluriharmonic) nor on the chart (chart changes
  are holomorphic), so quantifying over all frames and charts is the same as asking it for one.
- Measure zero: Z has measure zero when its image under every chart chartAt x (restricted to
  the chart domain) has Lebesgue measure zero in Cn n ≅ ℝ^(2n), using the outer measure, so Z
  need not be measurable. This is the standard notion on a smooth manifold, as chart changes
  are smooth.
- The metric is part of the data: main quantifies over L, the metric H and the null set Z,
  which is the same as assuming that such a metric exists.
- M lives in Type; nothing is lost.

Not formalized: the background facts quoted in the question (the Moishezon property,
Kawamata's theorem, Demailly's holomorphic Morse inequalities) and the failed argument; they
are context, not part of what is asked.
-/

namespace OMA.S_mo_441529

open scoped Manifold ContDiff LinearAlgebra.Projectivization

/-- Complex coordinate space of dimension m. -/
abbrev Cn (m : ℕ) := Fin m → ℂ

/-- A holomorphic line bundle on a complex manifold modelled on Cn n, presented by an open
cover U indexed by ι and nowhere vanishing holomorphic transition functions satisfying the
cocycle identity. On U i ∩ U j the frame over U j is g i j times the frame over U i. -/
structure HolLineBundle (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M] where
  ι : Type
  U : ι → Set M
  isOpen_U : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : ι → ι → M → ℂ
  holomorphic : ∀ i j, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ, ℂ) (g i j) (U i ∩ U j)
  ne_zero : ∀ i j x, x ∈ U i → x ∈ U j → g i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M]

/-- f is a global holomorphic section of the m-th tensor power of L, given by its
coefficients f i in the frames over U i: holomorphic on U i and related by the m-th powers
of the transition functions on overlaps. -/
def IsSectionOfPow (L : HolLineBundle n M) (m : ℕ) (f : L.ι → M → ℂ) : Prop :=
  (∀ i, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ, ℂ) (f i) (L.U i)) ∧
    ∀ i j x, x ∈ L.U i → x ∈ L.U j → f i x = L.g i j x ^ m * f j x

/-- L is semi-ample: for some m ≥ 1 the global holomorphic sections of the m-th tensor power
have no common zero (that power is base point free). -/
def IsSemiAmple (L : HolLineBundle n M) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ x : M, ∃ f : L.ι → M → ℂ,
    IsSectionOfPow L m f ∧ ∃ i, x ∈ L.U i ∧ f i x ≠ 0

/-- A smooth Hermitian metric on L, given by the squared norms h i of the frames over U i:
positive, smooth in every chart, and multiplied by the squared modulus of the transition
function under a change of frame. -/
structure HermitianMetric (L : HolLineBundle n M) where
  h : L.ι → M → ℝ
  pos : ∀ i x, x ∈ L.U i → 0 < h i x
  smooth : ∀ i (x : M), ContDiffOn ℝ ∞ (fun z => h i ((chartAt (Cn n) x).symm z))
    ((chartAt (Cn n) x).target ∩ (chartAt (Cn n) x).symm ⁻¹' L.U i)
  compat : ∀ i j x, x ∈ L.U i → x ∈ L.U j → h j x = Complex.normSq (L.g i j x) * h i x

/-- Four times the Levi form of a real function φ on Cn n at z in the direction v:
D²φ(z)(v, v) + D²φ(z)(i v, i v), which for C^2 functions equals
4 Σ ∂²φ/∂z_j∂z̄_k (z) v_j conj(v_k). -/
noncomputable def levi4 (φ : Cn n → ℝ) (z v : Cn n) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z v v + fderiv ℝ (fderiv ℝ φ) z (Complex.I • v) (Complex.I • v)

/-- The local weight -log h i of the metric, written in the chart at x. The Chern curvature
form of the metric over U i is i ∂∂̄ of this weight. -/
noncomputable def localWeight {L : HolLineBundle n M} (H : HermitianMetric L) (i : L.ι)
    (x : M) : Cn n → ℝ :=
  fun z => -Real.log (H.h i ((chartAt (Cn n) x).symm z))

/-- The curvature of the metric is non-negative everywhere: the Levi form of the local weight
is positive semidefinite at every point, in every frame and chart. -/
def CurvatureSemipositive {L : HolLineBundle n M} (H : HermitianMetric L) : Prop :=
  ∀ i (x p : M), p ∈ L.U i → p ∈ (chartAt (Cn n) x).source → ∀ v : Cn n,
    0 ≤ levi4 (localWeight H i x) (chartAt (Cn n) x p) v

/-- The curvature of the metric is strictly positive at p: the Levi form of the local weight
is positive definite at p, in every frame and chart around p. -/
def CurvaturePositiveAt {L : HolLineBundle n M} (H : HermitianMetric L) (p : M) : Prop :=
  ∀ i (x : M), p ∈ L.U i → p ∈ (chartAt (Cn n) x).source → ∀ v : Cn n, v ≠ 0 →
    0 < levi4 (localWeight H i x) (chartAt (Cn n) x p) v

variable (n) in
/-- Z has measure zero: its image in every chart has Lebesgue (outer) measure zero. -/
def IsMeasureZero (Z : Set M) : Prop :=
  ∀ x : M, MeasureTheory.volume ((chartAt (Cn n) x) '' (Z ∩ (chartAt (Cn n) x).source)) = 0

end

/-- An injective holomorphic immersion of a complex manifold modelled on Cn d into complex
projective N-space (the definition written for mo-316819, unchanged): near every point the
map is the class of a holomorphic nowhere zero lift s to Cn (N + 1), and a tangent vector
whose image under the derivative of s is a multiple of the value of s is zero. -/
def IsProjectiveEmbedding {d N : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Cn d) Y]
    (f : Y → ℙ ℂ (Cn (N + 1))) : Prop :=
  Function.Injective f ∧
    ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → Cn (N + 1),
      MDifferentiableOn 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn (N + 1)) s U ∧
      ∀ z ∈ U, ∃ hz : s z ≠ 0, f z = Projectivization.mk ℂ (s z) hz ∧
        ∀ (v : Cn d) (c : ℂ), c • s z = mfderiv 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn (N + 1)) s z v → v = 0

/-- On a projective manifold, a holomorphic line bundle with a smooth Hermitian metric whose
curvature is non-negative everywhere and strictly positive outside a set of measure zero is
semi-ample. This is the answer yes; a disproof of main answers the question no. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ω M],
      (∃ (N : ℕ) (f : M → ℙ ℂ (Cn (N + 1))), IsProjectiveEmbedding (d := n) f) →
      ∀ (L : HolLineBundle n M) (H : HermitianMetric L) (Z : Set M),
        IsMeasureZero n Z → CurvatureSemipositive H → (∀ p ∉ Z, CurvaturePositiveAt H p) →
        IsSemiAmple L := by
  sorry

end OMA.S_mo_441529

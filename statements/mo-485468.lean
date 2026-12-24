import Mathlib

/-!
# Are Hurwitz curves defined over the real numbers?

Source: https://mathoverflow.net/questions/485468
(MathOverflow question: Are Hurwitz curves defined over real numbers / totally real fields?)
Credit: @happyc0der

## The question

Closely paraphrased, with the two questions quoted: a Hurwitz curve C is a smooth projective
complex curve (Riemann surface) of genus g ≥ 2 with precisely 84(g − 1) automorphisms. By the
proof of Hurwitz's theorem there are finitely many C with given genus g, and they are all
defined over number fields. The asker recalls that for g = 3 (the Klein quartic), g = 7 (the
Fricke–Macbeath curve) and g = 14 (the first Hurwitz triplet) these curves are related to
Shimura curves and defined over totally real fields (over ℚ for g = 3, 7), and that Streit
showed the Macbeath–Hurwitz curves to be defined over ℚ(ζ₇ + ζ₇⁻¹). The asker suspects that in
general Hurwitz curves may not be defined over totally real fields, and asks: Is C always
defined over ℝ? Moreover, when is C defined over a totally real number field? The question has
no answers. In the comments, Moishe Kohan stated (2025-01-06) that all Hurwitz curves admit
antiholomorphic involutions (with 1-dimensional fixed point sets), which would mean the answer
is yes. The asker asked (2025-01-09) for a proof that they all have real structures (C ≅ C^τ for
a complex conjugation τ), remarking that the canonical Belyi map C → C/Aut(C) = ℙ¹ alone might
not help; none was given.

## What `main` states

`main` asserts the negative answer to the first question: it is not true that every Hurwitz
curve is defined over ℝ, that is, some Hurwitz curve has no model over ℝ. A proof of `main`
answers the question no; a disproof of `main` (a proof that every Hurwitz curve has a model over
ℝ) answers it yes.

Not stated here: the follow-up question, when is C defined over a totally real number field,
which asks open-endedly for a criterion and makes no definite claim; and the background facts
recalled in the question (finiteness in each genus, definability over number fields, the listed
examples).

## Modelling choices

* Curves are encoded by their function fields. Smooth projective irreducible curves over ℂ
  (equivalently compact Riemann surfaces) correspond, up to isomorphism, to finitely generated
  field extensions K of ℂ of transcendence degree 1, and automorphisms of the curve correspond
  to ℂ-algebra automorphisms of K, the two groups being anti-isomorphic and so of the same size
  (Hartshorne, Algebraic Geometry, Corollary I.6.12). Such a K is a field with an `Algebra ℂ K`
  that is finite over the subfield ℂ(t) for some t transcendental over ℂ
  (`IsComplexCurveFunctionField`, as in the merged statement mo-418665).
* The genus g is the dimension over ℂ of the space H⁰(C, Ω¹) of regular (holomorphic)
  differentials. In the function field these are the elements of Ω_{K/ℂ}
  (`KaehlerDifferential ℂ K`) that lie, for every valuation subring V of K containing ℂ, in the
  ℂ-span of the a·db with a, b in V (`regularDifferentials`, as in the merged statement
  mo-332763). Those valuation subrings are K itself, which imposes no condition, and the local
  rings O_P of the points P of C; at O_P the span is O_P·dt for a local parameter t, that is,
  the differentials regular at P.
* Hurwitz curve: 2 ≤ g and the group K ≃ₐ[ℂ] K has exactly 84(g − 1) elements (`Nat.card`, which
  is 0 for an infinite type, so the equation includes finiteness).
* Defined over ℝ means having a model over ℝ: C ≅ C₀ ×_ℝ ℂ over ℂ for a smooth projective
  geometrically integral curve C₀ over ℝ. On function fields: K has a subfield L containing the
  image of ℝ, with i ∉ L and K = L + i·L (`DefinedOverReal`). Given C₀, take L = ℝ(C₀) inside
  K = L ⊗_ℝ ℂ. Conversely, given L, the map L ⊗_ℝ ℂ → K is an isomorphism of ℂ-algebras (onto
  because K = L + i·L, injective because i ∉ L); L is a function field of one variable over ℝ in
  which ℝ is algebraically closed (as i ∉ L), hence the function field of a smooth projective
  geometrically integral curve C₀ over ℝ, and C₀ ×_ℝ ℂ has function field K, so it is isomorphic
  to C. Equivalently (Weil descent) C has an antiholomorphic involution, with fixed field L.
  This is the existence of a real model, as asked, which is stronger than C being isomorphic to
  its complex conjugate (field of moduli inside ℝ). For Hurwitz curves the two notions agree, so
  `main` does not depend on which is meant (the asker glosses real structure as C ≅ C^τ in a
  comment). An isomorphism C ≅ C^τ gives an anticonformal automorphism of C. By the argument in
  the Status section (writing C = H/N as there, with N normal of finite index in Δ(2,3,7)), N is
  then normal in the extended triangle group, and the image of any reflection of that group is an
  anticonformal involution of C, so C has a real model.
* K ranges over `Type`; every function field of a complex curve has a copy there.

## Status and the direction of `main`

G. A. Jones, Regularity properties of Macbeath-Hurwitz and related maps and surfaces
(arXiv:2505.02089, v2, Section 3), explains that for a Hurwitz surface S = H/N, with N normal of
finite index in the triangle group Δ(2,3,7), the associated Hurwitz map of type {3,7} is fully
regular exactly when N is normal in the extended triangle group, and that its
orientation-reversing automorphisms then act as anticonformal automorphisms of S. The same
section warns that not all Hurwitz maps are fully regular: the smallest examples are a chiral
pair of genus 17 (denoted C17.1 in the map censuses of Conder and of Conder and Potočnik),
obtained from the two 3-dimensional direct summands of the mod 2 homology of Klein's quartic.
Conversely (a step not spelled out in that source): an anticonformal automorphism of S lifts to
an orientation-reversing isometry h of H normalizing N. The normalizer of N in PSL(2,ℝ) is a
Fuchsian group containing Δ(2,3,7), hence equal to it because Δ(2,3,7) is a maximal Fuchsian
group; so h normalizes Δ(2,3,7), lies in the extended triangle group (the normalizer of Δ(2,3,7)
in the isometry group of H), and together with Δ(2,3,7) generates it, so N is normal in the
extended triangle group and the map is fully regular. Hence a chiral Hurwitz curve has no
anticonformal automorphism, is not isomorphic to its complex conjugate, and has no model over ℝ.
This is why `main` asserts the negative answer.

Numerical control (Python): in the group of order 1344 = 84·16 of signed permutations of the
seven imaginary octonion units preserving the octonion product, there are 5376 pairs (x, y) with
x of order 2, y of order 3 and xy of order 7, all generating the group; they form two orbits of
2688 under its automorphism group, and (x, y) ↦ (x⁻¹, y⁻¹) exchanges the two orbits. In
AGL(3,2), also of order 1344, no such pair generates. So the two Hurwitz curves of genus 17 with
this automorphism group are complex conjugate to each other and not isomorphic, and neither has
a model over ℝ.

This contradicts Moishe Kohan's comment: each curve of the genus-17 chiral pair has no
anticonformal automorphism at all, so no antiholomorphic involution. (G. A. Jones, Ree groups
and Riemann surfaces, J. Algebra 165 (1994), 41–62, cited as [16] in the same section of
arXiv:2505.02089, shows that the Hurwitz maps from the small Ree groups ²G₂(3^e), e > 1 odd, are
all chiral; by the argument above, their Hurwitz curves have no model over ℝ either.)
-/

namespace OMA.S_mo_485468

/-- A function field of one variable over ℂ: a field over ℂ that is finite over the rational
function field ℂ(t) for some t transcendental over ℂ (as in mo-418665). These are exactly the
function fields of the smooth projective complex curves. -/
def IsComplexCurveFunctionField (K : Type*) [Field K] [Algebra ℂ K] : Prop :=
  ∃ t : K, Transcendental ℂ t ∧ Module.Finite (IntermediateField.adjoin ℂ {t}) K

/-- Rational differentials of K over k that are regular at every valuation subring of K
containing k (as in mo-332763): at a valuation subring V they must lie in the k-span of the
a·db with a, b in V, which is the image of the differentials of V. -/
noncomputable def regularDifferentials (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Submodule k (KaehlerDifferential k K) :=
  ⨅ (V : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ V),
    Submodule.span k {ω | ∃ a ∈ V, ∃ b ∈ V, ω = a • KaehlerDifferential.D k K b}

/-- The genus of a complex curve with function field K: the dimension over ℂ of its space of
regular differentials. -/
noncomputable def genus (K : Type*) [Field K] [Algebra ℂ K] : ℕ :=
  Module.finrank ℂ (regularDifferentials ℂ K)

/-- K is the function field of a Hurwitz curve: a smooth projective complex curve of genus
g ≥ 2 with exactly 84(g − 1) automorphisms. -/
def IsHurwitzCurve (K : Type*) [Field K] [Algebra ℂ K] : Prop :=
  IsComplexCurveFunctionField K ∧ 2 ≤ genus K ∧
    Nat.card (K ≃ₐ[ℂ] K) = 84 * (genus K - 1)

/-- The curve with function field K is defined over ℝ: K = L ⊗_ℝ ℂ for a subfield L of K
containing ℝ, expressed as K = L + i·L with i ∉ L. Then L is the function field of a real
model of the curve. -/
def DefinedOverReal (K : Type*) [Field K] [Algebra ℂ K] : Prop :=
  ∃ L : Subfield K, (∀ r : ℝ, algebraMap ℂ K (r : ℂ) ∈ L) ∧
    algebraMap ℂ K Complex.I ∉ L ∧
    ∀ x : K, ∃ a ∈ L, ∃ b ∈ L, x = a + algebraMap ℂ K Complex.I * b

/-- Negative answer: not every Hurwitz curve is defined over ℝ. -/
theorem main :
    ¬ ∀ (K : Type) [Field K] [Algebra ℂ K], IsHurwitzCurve K → DefinedOverReal K := by
  sorry

end OMA.S_mo_485468

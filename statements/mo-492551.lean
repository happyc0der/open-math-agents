import Mathlib

/-!
# Square root of canonical bundle of curves

Source: https://mathoverflow.net/questions/492551 (asked by Kim on 2025-05-13; CC BY-SA 4.0).

## The question

Let C be a smooth projective complex curve of genus g ≥ 3. Given two very ample line bundles
L_1 and L_2 of degree g - 1 such that L_1^{⊗2} = L_2^{⊗2} = ω_C. Assume that
h^0(L_2) ≤ h^0(L_1) = g/3 + 1 and L_1 induces an embedding C ↪ P^{g/3} which realizes C as an
extremal curve in the sense of Castelnuovo. Is it always true that h^0(L_2) = h^0(L_1)?

An edit made the same day, after the first two comments, adds: An equivalent form of this
question is: if L_1 is very ample with L_1^{⊗2} = ω_C such that C ↪ P^{g/3} = P(H^0(L_1)) is an
embedding of extremal curve, then does any other very ample square root L_2 of ω_C also induce an
embedding of extremal curve C ↪ P(H^0(L_2))?

## Status of the thread

There are no answers. In the comments Will Sawin restates the question: if h^0(L_1) = g/3 + 1 and
L_1 embeds C as an extremal curve, does L_1 minimize h^0(L) among all L with L^{⊗2} = ω_C? The
asker agrees, adding that this is the question if all such L are very ample, since L_2 is assumed
very ample. Will Sawin then writes that this seems very unlikely to him: in the moduli space of
spin curves (pairs C, L with L a square root of ω_C) the locus where dim H^0(C, L) ≥ 3 is
nonempty of codimension 3, probably an open subset of it has L very ample, and he would expect
its intersection with the moduli space of Castelnuovo extremal curves to be generic, not contained
in the much smaller locus where h^0(C, L) ≥ g/3 + 1. So the question is open, and the one expert
comment expects the answer no.

## What `main` asserts

`main` asserts the affirmative answer, the question as asked: for every such C, L_1 and L_2,
h^0(L_2) = h^0(L_1). A disproof of `main` (a curve with two very ample square roots L_1, L_2 of
ω_C as above and h^0(L_2) < h^0(L_1)) answers no, which is what Will Sawin's comment expects.

## Modelling choices

* Curves. The setup is copied unchanged from the merged statement wp-green-s-conjecture
  (`FieldSpec`, `projectiveGrading`, `projectiveBase`, `IsProjectiveOver`, `stalkConstants`,
  `curveAlgebra`, `IsDivisor`, `degree`, `IsCanonical`, `Sections`, `sectionRank`), with ground
  field ℂ. `C` is an integral scheme (nonempty, irreducible and reduced) with a smooth morphism
  `f : C ⟶ Spec ℂ` that factors through a closed immersion into some
  `P^N = Proj ℂ[x_0, ..., x_N]` over `Spec ℂ` (`IsProjectiveOver f`), and `C` has Krull
  dimension 1. These are exactly the smooth projective connected complex curves (smooth implies
  reduced, and smooth plus connected implies irreducible). `IsLocallyNoetherian C`, needed by
  Mathlib's `Scheme.ord`, follows from finite type over ℂ.
* Divisors and h^0. A divisor is a finitely supported `D : C →₀ ℤ` supported at points of
  coheight 1 (`IsDivisor`; coheight is for Mathlib's specialization order, in which the generic
  point is the top element, so on a curve these are the closed points). `degree D` is the sum of
  the coefficients, and `sectionRank f D` is the ℂ-dimension of the span of
  `L(D) = {s ∈ K(C) | s = 0 or div s + D ≥ 0}`, with Mathlib's order of vanishing `Scheme.ord`
  (positive at zeros). On a smooth projective curve this is h^0(C, O_C(D)).
* Line bundles. Every line bundle on a smooth projective curve is O_C(D) for a divisor D, so L_1
  and L_2 are given by divisors `L₁`, `L₂`, with h^0(L_i) = `sectionRank f L_i` and
  deg L_i = `degree L_i`.
* ω_C and the genus. `IsCanonical f D` says that D is the divisor of a nonzero rational
  differential ω in Ω_{K(C)/ℂ}, its order at each closed point x being computed against an element
  a of the local ring at x whose differential da is a basis of the Kähler differentials of that
  local ring over ℂ. Canonical divisors form one linear equivalence class, so O_C(D) ≅ ω_C exactly
  when `IsCanonical f D`, and the genus is g = h^0(ω_C) = `sectionRank f canonical` for any
  canonical divisor (`main` quantifies over all of them). g ≥ 3 is `3 ≤ sectionRank f canonical`.
* Square roots of ω_C. Since L^{⊗2} = O_C(2 L), the condition L^{⊗2} ≅ ω_C is
  `IsCanonical f ((2 : ℤ) • L)`.
* Very ample (`IsVeryAmple`). Hartshorne, Algebraic Geometry, Proposition IV.3.1(b): on a curve
  (complete and nonsingular over an algebraically closed field) a divisor D is very ample if and
  only if dim |D - P - Q| = dim |D| - 2 for all closed points P and Q, the case P = Q included.
  Since dim |E| = h^0(E) - 1 (and -1 for the empty system), this is h^0(D - P - Q) + 2 = h^0(D)
  in ℕ; when h^0(D) ≤ 1 both forms fail. For very ample D the complete linear system |D| embeds C
  in P(H^0(D)) = P^r, r = h^0(D) - 1, as a nondegenerate curve of degree deg D. So the phrase
  L_1 induces an embedding C ↪ P^{g/3} is the very ampleness of L_1 together with
  h^0(L_1) = g/3 + 1.
* h^0(L_1) = g/3 + 1 is `3 * sectionRank f L₁ = sectionRank f canonical + 3` in ℕ, which forces
  3 ∣ g, as the source does implicitly (P^{g/3}).
* Extremal in the sense of Castelnuovo. Castelnuovo's bound: a nondegenerate irreducible curve of
  degree d and genus g in P^r, r ≥ 2, has g ≤ π(d, r), where m = ⌊(d - 1)/(r - 1)⌋,
  d - 1 = m (r - 1) + ε and π(d, r) = m (m - 1)/2 · (r - 1) + m ε (Arbarello, Cornalba, Griffiths
  and Harris, Geometry of Algebraic Curves I, Chapter III, Section 2; for r = 3 Hartshorne IV.6.4);
  the curve is extremal when g = π(d, r). For the embedding by |L_1| one has d = g - 1,
  r = h^0(L_1) - 1, and the genus is g, so the hypothesis reads `2 ≤ r` and
  `castelnuovo (g - 1) r = g`. `castelnuovo d r` computes π(d, r) in ℕ: m (m - 1) is even, so the
  division by 2 is exact, and r ≥ 2 rules out division by zero. It agrees with (d - 1)(d - 2)/2
  for r = 2 and with Hartshorne's d^2/4 - d + 1 (d even), (d^2 - 1)/4 - d + 1 (d odd) for r = 3.
* The hypotheses deg L_i = g - 1 (implied by L_i^{⊗2} ≅ ω_C), h^0(L_2) ≤ h^0(L_1) and the
  extremality of the embedding by |L_1| (both implied by the other hypotheses, see Background)
  are kept, as in the source.

## Background (not from the source; only the arithmetic is checked, in scratch files)

* For g = 3k with k ≥ 2, π(3k - 1, k) = 3k = g. So once L_1 is very ample with
  h^0(L_1) = g/3 + 1, the embedded curve is automatically extremal; also d = 3k - 1 ≥ 2k + 1 =
  2r + 1, a range that some texts impose on extremal curves.
* For r > k, π(3k - 1, r) < 3k, so by Castelnuovo's bound every very ample L_2 of degree g - 1 has
  h^0(L_2) ≤ g/3 + 1. For 2 ≤ r < k, π(3k - 1, r) > 3k, so the embedding by |L_2| is extremal
  exactly when h^0(L_2) = h^0(L_1). This is why the two forms of the question agree.
* g = 3: h^0(L_1) = 2 would embed C in P^1, which is impossible; in `main` the condition `2 ≤ r`
  fails. g = 6 and g = 9: the answer is yes, because a very ample L_2 has h^0(L_2) ≥ 3, and
  h^0(L_2) = 3 would make C a smooth plane curve of degree g - 1, of genus (g - 2)(g - 3)/2, which
  equals g only for g = 6. So g = 12 is the first open case.
* All hypotheses hold, with L_2 = L_1, for a smooth plane quintic (g = 6) with L_1 = O(1), for a
  smooth curve of bidegree (4, 4) on a smooth quadric surface in P^3 (g = 9) with L_1 = O(1), and
  for a smooth plane septic (g = 15) with L_1 = O(2).
-/

namespace OMA.S_mo_492551

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

abbrev FieldSpec (K : Type) [Field K] : Scheme := Spec (CommRingCat.of K)

abbrev projectiveGrading (K : Type) [Field K] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K

local instance (K : Type) [Field K] (N : ℕ) :
    GradedAlgebra (projectiveGrading K N) :=
  MvPolynomial.gradedAlgebra

def projectiveBase (K : Type) [Field K] (N : ℕ) :
    Proj (projectiveGrading K N) ⟶ FieldSpec K :=
  Proj.toSpecZero (projectiveGrading K N) ≫ Spec.map (CommRingCat.ofHom
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) })

def IsProjectiveOver {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ Proj (projectiveGrading K N)),
    IsClosedImmersion i ∧ i ≫ projectiveBase K N = f

/-- The ground field embeds in each local ring through the structure morphism. -/
def stalkConstants {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) (x : X) :
    K →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x (by trivial)).hom

section Curve

variable {K : Type} [Field K] {C : Scheme} [IsIntegral C] [IsLocallyNoetherian C]
variable (f : C ⟶ FieldSpec K)

abbrev curveAlgebra : Algebra K C.functionField :=
  (stalkConstants f (genericPoint C)).toAlgebra

/-- A divisor on the curve is a finite integer sum of closed points. -/
def IsDivisor (D : C →₀ ℤ) : Prop :=
  ∀ x : C, D x ≠ 0 → coheight x = 1

def degree (D : C →₀ ℤ) : ℤ :=
  D.sum (fun _ i => i)

/-- Orders of a nonzero rational differential with respect to regular local generators. -/
def IsCanonical (D : C →₀ ℤ) : Prop :=
  letI := curveAlgebra f
  ∃ ω : Ω[C.functionField⁄K], ω ≠ 0 ∧ IsDivisor D ∧
    ∀ x : C, coheight x = 1 →
      ∃ (a : C.presheaf.stalk x) (u : C.functionField),
        u ≠ 0 ∧
        (letI : Algebra K (C.presheaf.stalk x) := (stalkConstants f x).toAlgebra
         ∃ b : Module.Basis (Fin 1) (C.presheaf.stalk x) Ω[C.presheaf.stalk x⁄K],
           b 0 = KaehlerDifferential.D K (C.presheaf.stalk x) a) ∧
        ω = u • KaehlerDifferential.D K C.functionField
          (algebraMap (C.presheaf.stalk x) C.functionField a) ∧
        D x = Scheme.ord u x

/-- Rational sections of the divisor line bundle, including the zero section. -/
abbrev Sections (D : C →₀ ℤ) :=
  letI := curveAlgebra f
  Submodule.span K {s : C.functionField |
    s = 0 ∨ ∀ x : C, coheight x = 1 → 0 ≤ Scheme.ord s x + D x}

def sectionRank (D : C →₀ ℤ) : ℕ :=
  letI := curveAlgebra f
  Module.finrank K (Sections f D)

/-- Very ampleness of a divisor on a curve, by Hartshorne, Proposition IV.3.1(b):
`D` is very ample if and only if `dim |D - P - Q| = dim |D| - 2` for all closed points `P`, `Q`
(including `P = Q`), that is `h^0(D - P - Q) + 2 = h^0(D)`. -/
def IsVeryAmple (D : C →₀ ℤ) : Prop :=
  IsDivisor D ∧ ∀ P Q : C, coheight P = 1 → coheight Q = 1 →
    sectionRank f (D - Finsupp.single P 1 - Finsupp.single Q 1) + 2 = sectionRank f D

end Curve

/-- Castelnuovo's number `π(d, r)` (meant for `r ≥ 2`): with `m = ⌊(d - 1)/(r - 1)⌋` and
`d - 1 = m (r - 1) + ε`, `π(d, r) = m (m - 1)/2 · (r - 1) + m ε`. A nondegenerate irreducible
curve of degree `d` in `P^r` has genus at most `π(d, r)`, and it is extremal when equality holds. -/
def castelnuovo (d r : ℕ) : ℕ :=
  let m := (d - 1) / (r - 1)
  let ε := (d - 1) - m * (r - 1)
  m * (m - 1) / 2 * (r - 1) + m * ε

/-- Let `C` be a smooth projective connected complex curve of genus `g = h^0(ω_C) ≥ 3`, and let
`L₁`, `L₂` be very ample divisors of degree `g - 1` with `2 L₁` and `2 L₂` canonical (square roots
of `ω_C`). If `h^0(L₂) ≤ h^0(L₁) = g/3 + 1` and the embedding of `C` by `|L₁|` in `P^r`,
`r = h^0(L₁) - 1 = g/3`, is extremal in the sense of Castelnuovo (`r ≥ 2` and `g = π(g - 1, r)`),
then `h^0(L₂) = h^0(L₁)`. -/
theorem main :
    ∀ (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec ℂ),
      Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
      ∀ canonical : C →₀ ℤ, IsCanonical f canonical → 3 ≤ sectionRank f canonical →
      ∀ L₁ L₂ : C →₀ ℤ,
        IsVeryAmple f L₁ → IsVeryAmple f L₂ →
        degree L₁ = (sectionRank f canonical : ℤ) - 1 →
        degree L₂ = (sectionRank f canonical : ℤ) - 1 →
        IsCanonical f ((2 : ℤ) • L₁) → IsCanonical f ((2 : ℤ) • L₂) →
        sectionRank f L₂ ≤ sectionRank f L₁ →
        3 * sectionRank f L₁ = sectionRank f canonical + 3 →
        (2 ≤ sectionRank f L₁ - 1 ∧
          castelnuovo (sectionRank f canonical - 1) (sectionRank f L₁ - 1) =
            sectionRank f canonical) →
        sectionRank f L₂ = sectionRank f L₁ := by
  sorry

end

end OMA.S_mo_492551

import Mathlib

/-!
# A question about fiber bundles in algebraic geometry

Source: https://mathoverflow.net/questions/127450
Asked by: Oliver Straser
Credit: @happyc0der

The question. Let F, E, B be complex algebraic varieties such that there exists a fiber bundle
F → E → B, where all morphisms are assumed to be algebraic. If F and B are projective (resp.
quasi-projective), is then the total space E also projective (resp. quasi-projective)? The
asker adds: I think both statements are wrong but I can't construct counterexamples.

What fiber bundle means. Asked in the comments for his definition of a fiber bundle, the asker
answered: I would say locally trivial in the Zariski topology! In a later comment he repeats
that he first really thought about the obvious (naive) definition of a fiber bundle in the
Zariski topology. That comment also says he would be glad to hear of results for morphisms
that are fiber bundles in the étale topology, for maybe a very restrictive class of varieties
B and F; this further wish is open-ended and is not formalized. Another commenter remarks that
Zariski-local triviality is very restrictive and that one usually uses the étale topology. A
comment points to Hartshorne, Algebraic Geometry, Chapter II, Proposition 7.10 as related.

Status and direction. The question has no posted answer. Following the asker's expectation
that both statements are wrong, `main` asserts the answer no to both questions: some
Zariski-locally trivial bundle with projective fiber and base has a total space that is not
projective, and some Zariski-locally trivial bundle with quasi-projective fiber and base has a
total space that is not quasi-projective. A proof of `main` gives both counterexamples; a
disproof of `main` would show that at least one of the two implications always holds. (A
counterexample to the first question is also one to the second: its total space is proper
over ℂ, and a proper quasi-projective variety is projective. Both conjuncts are kept because
the source asks both questions.)

Modelling choices.
* All schemes are in `Scheme.{0}`. Being over ℂ is an explicit structure map to Spec ℂ: `sF`
  for F and `sB` for B. E is over ℂ through p, that is by `p ≫ sB`, so p is a morphism of
  varieties over ℂ.
* Variety over ℂ, in Hartshorne's convention: an integral scheme that is separated and of
  finite type over ℂ (the structure map is separated, locally of finite type and
  quasi-compact). No normality or smoothness is assumed, as in the source.
* Projective n-space over ℂ is the fibre product of Spec ℂ and Proj ℤ[x₀, …, xₙ] over the
  terminal scheme Spec ℤ; Mathlib has no projective space of its own. Projective: a closed
  immersion into some ℙⁿ_ℂ, compatible with the maps to Spec ℂ. Quasi-projective: an
  immersion (a locally closed embedding, Mathlib `IsImmersion`) into some ℙⁿ_ℂ, compatible
  with the maps to Spec ℂ; for schemes of finite type over a field this is the same as being
  an open subscheme of a projective scheme.
* Fiber bundle with fiber F, locally trivial in the Zariski topology: every point of B has a
  Zariski open neighbourhood U such that the part of E over U (the fibre product of p and the
  inclusion of U) is isomorphic over U to U ×_ℂ F. An isomorphism over U is automatically one
  over ℂ. The fiber F is the variety named in the question and is the same for all U.
* E is required to be a variety, as in the question. Each of the two questions is one
  conjunct of `main`, with the same hypotheses on F, E, B and p.
-/

namespace OMA.S_mo_127450

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The standard grading of the polynomial ring ℤ[x₀, …, xₙ] by total degree. -/
noncomputable local instance gradedFin (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ) :=
  MvPolynomial.gradedAlgebra

/-- The base scheme Spec ℂ. -/
noncomputable abbrev SpecC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- Projective n-space over a scheme S: the fibre product of S and Proj ℤ[x₀, …, xₙ]
over the terminal scheme Spec ℤ. -/
noncomputable abbrev projSpace (n : ℕ) (S : Scheme.{0}) : Scheme.{0} :=
  pullback (terminal.from S)
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ)))

/-- The projection from projective n-space over S to S. -/
noncomputable abbrev projSpaceTo (n : ℕ) (S : Scheme.{0}) : projSpace n S ⟶ S :=
  pullback.fst _ _

/-- A scheme X with structure map sX to Spec ℂ is a complex variety (Hartshorne): X is
integral, and sX is separated and of finite type. -/
def IsComplexVariety {X : Scheme.{0}} (sX : X ⟶ SpecC) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ IsSeparated sX ∧ LocallyOfFiniteType sX ∧ QuasiCompact sX

/-- X is projective over ℂ: it has a closed immersion into some projective space over ℂ,
compatible with the structure maps. -/
def IsProjectiveC {X : Scheme.{0}} (sX : X ⟶ SpecC) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projSpace n SpecC), IsClosedImmersion i ∧ i ≫ projSpaceTo n SpecC = sX

/-- X is quasi-projective over ℂ: it has an immersion (a locally closed embedding) into some
projective space over ℂ, compatible with the structure maps. -/
def IsQuasiProjectiveC {X : Scheme.{0}} (sX : X ⟶ SpecC) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projSpace n SpecC), IsImmersion i ∧ i ≫ projSpaceTo n SpecC = sX

/-- p : E ⟶ B is a fiber bundle with fiber F, locally trivial in the Zariski topology: every
point of B has an open neighbourhood U such that the part of E over U (the fibre product of p
and the inclusion of U) is isomorphic over U to U ×_ℂ F. -/
def IsZariskiFiberBundle {B E F : Scheme.{0}} (sB : B ⟶ SpecC) (sF : F ⟶ SpecC)
    (p : E ⟶ B) : Prop :=
  ∀ b : B, ∃ U : B.Opens, b ∈ U ∧
    ∃ e : pullback p U.ι ≅ pullback (U.ι ≫ sB) sF,
      e.hom ≫ pullback.fst (U.ι ≫ sB) sF = pullback.snd p U.ι

/-- The answer is no to both questions. First conjunct: it is not the case that for all
complex varieties F, E, B and every Zariski-locally trivial fiber bundle p : E ⟶ B with fiber
F, projectivity of F and B implies projectivity of E. Second conjunct: the same with
quasi-projective in place of projective. -/
theorem main :
    (¬ ∀ (F E B : Scheme.{0}) (sF : F ⟶ SpecC) (sB : B ⟶ SpecC) (p : E ⟶ B),
      IsComplexVariety sF → IsComplexVariety sB → IsComplexVariety (p ≫ sB) →
      IsZariskiFiberBundle sB sF p →
      IsProjectiveC sF → IsProjectiveC sB → IsProjectiveC (p ≫ sB)) ∧
    (¬ ∀ (F E B : Scheme.{0}) (sF : F ⟶ SpecC) (sB : B ⟶ SpecC) (p : E ⟶ B),
      IsComplexVariety sF → IsComplexVariety sB → IsComplexVariety (p ≫ sB) →
      IsZariskiFiberBundle sB sF p →
      IsQuasiProjectiveC sF → IsQuasiProjectiveC sB → IsQuasiProjectiveC (p ≫ sB)) := by
  sorry

end OMA.S_mo_127450

import Mathlib

/-!
# Are stably birational varieties birational?

Source: https://mathoverflow.net/questions/238254

The question calls two (irreducible) algebraic varieties X and Y stably birational if
X × ℙⁿ is birational to Y × ℙⁿ for some n ≥ 0, and asks: if X and Y are stably birational,
then are they birational? The asker adds that for curves this is an easy exercise, that the
case of surfaces is also true as far as they know, and that for large dimension the result of
Beauville, Colliot-Thélène, Sansuc and Swinnerton-Dyer (Annals of Math 1985) says that the
answer is no in general. They ask for references and for more recent results or examples.

`main` asserts the negative answer recorded in the question: over ℂ, it is not true that any
two stably birational varieties are birational. A proof of `main` confirms the answer no; a
disproof would show that stably birational complex varieties are always birational.

Modelling choices:
* Base field. The question names none. We work over ℂ, the setting of the cited 1985 result:
  a complex threefold X that is not rational while X × ℙ³ is rational, so that X and ℙ³ are
  stably birational with n = 3 but not birational. A counterexample over ℂ answers the question
  negatively for varieties in general.
* Variety. A variety over a field is an integral scheme whose structure morphism is separated
  and of finite type (locally of finite type and quasi-compact), as in the merged statement
  mo-78436. Integrality covers the word irreducible in the question. The cited counterexample
  can be taken smooth and projective, and so is ℙ³, so stricter conventions for the word
  variety give the same answer.
* Projective space. ℙⁿ over a field k is Proj of k[x₀, …, xₙ] graded by total degree, with its
  structure morphism to Spec k through the degree zero part. X × ℙⁿ is the fibre product of X
  and ℙⁿ over Spec k, with its structure morphism to Spec k through X.
* Birational. Birational means birational over the base field: Mathlib's Scheme.BirationalOver,
  an isomorphism between dense open subschemes that commutes with the morphisms to Spec k.
  For integral schemes every nonempty open subscheme is dense, so this is the usual notion.
* Exponent. The same n is used for X and Y, as in the question, and n = 0 is allowed. With
  the same n, stably birational varieties have the same dimension. (With independent exponents
  a point and the affine line would already be stably birational, so the question needs the
  same n, or equal dimensions.)
* Not formalized: the asides on curves and surfaces with their requests for references, and
  the request for more recent results or examples.
-/

namespace OMA.S_mo_238254

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- A variety over the base `S`: an integral scheme `X` whose structure morphism `s` is
separated, locally of finite type and quasi-compact (that is, of finite type). -/
def IsVariety {S X : Scheme.{u}} (s : X ⟶ S) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s

/-- The polynomial ring `k[x₀, …, xₙ]` in `n + 1` variables, graded by total degree. -/
abbrev homogeneousCoordinates (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- The grading of `k[x₀, …, xₙ]` by total degree. -/
noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    GradedAlgebra (homogeneousCoordinates k n) :=
  MvPolynomial.gradedAlgebra

/-- Projective `n`-space over the field `k`, as `Proj k[x₀, …, xₙ]`. -/
noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (homogeneousCoordinates k n)

/-- The structure morphism of projective `n`-space to `Spec k`, through the degree zero part
of its homogeneous coordinate ring. -/
noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  Proj.toSpecZero (homogeneousCoordinates k n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousCoordinates k n 0)))

/-- The structure morphism to `Spec k` of `X × ℙⁿ`, the fibre product over `Spec k` of `s` and
the structure morphism of projective `n`-space; it factors through the projection to `X`. -/
noncomputable def timesProjectiveSpace {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (n : ℕ) : pullback s (projectiveSpaceMap k n) ⟶ Spec (.of k) :=
  pullback.fst s (projectiveSpaceMap k n) ≫ s

/-- `X` and `Y` are stably birational over `k`: for some `n ≥ 0`, `X × ℙⁿ` and `Y × ℙⁿ` are
birational over `k`. -/
def StablyBirational {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) : Prop :=
  ∃ n : ℕ, Scheme.BirationalOver (timesProjectiveSpace sX n) (timesProjectiveSpace sY n)

/-- The negative answer: stably birational complex varieties need not be birational. -/
theorem main :
    ¬ ∀ (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) (sY : Y ⟶ Spec (.of ℂ)),
      IsVariety sX → IsVariety sY → StablyBirational sX sY →
        Scheme.BirationalOver sX sY := by
  sorry

end OMA.S_mo_238254

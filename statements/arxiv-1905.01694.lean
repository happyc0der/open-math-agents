import Mathlib

/-!
# Differential Inequalities and Univalent Functions

Source: https://arxiv.org/abs/1905.01694 (R. M. Ali, M. Obradović, S. Ponnusamy)
Credit: @marcusbuffett

Conjecture 2 of the paper, announced in its abstract (functions in `M` are not necessarily
starlike): the class `M` is not contained in the class `S*` of starlike functions, i.e. some
`f ∈ M` is not starlike in the unit disk `𝔻`. A proof of `main` confirms the conjecture; a
disproof shows `M ⊆ S*`.

Corrected: `main` used to state the closure of the classes `U, P, M, N` under the harmonic
mean `2 f g / (f + g)` (Theorems 1, 2, 3 of the paper and the remark after Theorem 3), results
the paper proves, instead of its open Conjecture 2; `IsNormalized`, `opM` and `classM` are kept
unchanged, `IsStarlike` is added, and the definitions used only by the old `main` are removed.

Conventions.
* Functions are modelled as `ℂ → ℂ`; every condition below only involves their values on `𝔻`.
* `A`: functions holomorphic in `𝔻` with `f 0 = 0` and `f' 0 = 1`. The class `M` is defined
  by an inequality involving `z / f(z)` and its derivatives at every `z ∈ 𝔻`; this only makes
  sense when `z / f(z)` is holomorphic in `𝔻`, i.e. `f(z) ≠ 0` for `z ∈ 𝔻 \ {0}` (for the
  class itself this is automatic, as it consists of univalent functions). We record this
  standing requirement explicitly.
* The value of `z / f(z)` at `z = 0` is the removable value `1`, which Lean's division does
  not produce, so the defining inequality is imposed for `z ∈ 𝔻, z ≠ 0`. Since the operator
  is continuous on `𝔻` (being built from the holomorphic function `z / f(z)`), this is
  equivalent to imposing it on all of `𝔻`.
* `S*` (Section 1 of the paper): `f ∈ A` is starlike if it is univalent in `𝔻` and maps `𝔻`
  onto a domain starlike with respect to the origin (the paper also quotes the equivalent
  analytic test `Re (z f'(z) / f(z)) > 0`). Members of `M` lie in `A`, so for them `f ∉ S*`
  is the negation of `IsStarlike f`.
-/

namespace OMA.S_arxiv_1905_01694

open Metric

/-- Normalized holomorphic functions in the unit disk (class `A`) for which `z / f(z)` is
holomorphic in `𝔻`. -/
def IsNormalized (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0

/-- `M_f(z) = z^2 (z / f(z))'' + f'(z) (z / f(z))^2 - 1`. -/
noncomputable def opM (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv^[2] (fun w => w / f w) z + deriv f z * (z / f z) ^ 2 - 1

/-- The class `M`: `|M_f(z)| ≤ 1` in `𝔻`. -/
def classM : Set (ℂ → ℂ) :=
  {f | IsNormalized f ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖opM f z‖ ≤ 1}

/-- `f` is starlike in `𝔻`: it is univalent (injective) in `𝔻` and the image `f(𝔻)` is
starlike with respect to the origin, i.e. contains the segment from `0` to each of its
points. -/
def IsStarlike (f : ℂ → ℂ) : Prop :=
  Set.InjOn f (ball 0 1) ∧ StarConvex ℝ (0 : ℂ) (f '' ball 0 1)

/-- Conjecture 2 of the paper: the class `M` is not contained in `S*`, i.e. some `f ∈ M` is
not starlike in `𝔻`. -/
theorem main : ∃ f : ℂ → ℂ, f ∈ classM ∧ ¬ IsStarlike f := by
  sorry

end OMA.S_arxiv_1905_01694

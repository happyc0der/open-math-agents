import Mathlib

/-!
# Univalency of the generalized Suffridge polynomials

Source: https://arxiv.org/abs/2007.09255
Authors: Jimmy Dillies, Dmitriy Dmitrishin, and Alex Stokolos
Credit: @marcusbuffett

Section 9, equation (5) and the conjecture immediately following it. The printed
minus sign on the lower endpoint conflicts with the stated negative lower bound
and Figure 4(f). Here the lower endpoint is the negative parameter itself.
At μ = -1 we use the value given explicitly in Section 9.

Correction: main now requires 3 ≤ n instead of 0 < n. The source leaves the range
of N implicit, but for N = 1 and N = 2 the family (5) does not depend on μ (it is
z, respectively z + z^2/2, since sin(π(1+μ)/(2+μ)) = sin(π/(2+μ))), so the clause
that the segment cannot be enlarged fails trivially there; the previous version
was refuted by N = 1 alone. From N = 3 on the family depends on μ, for example
G_{3,μ}(z) = z + (4/3) cos(π/(3+μ)) z^2 + z^3/3.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2007_09255

noncomputable def generalizedSuffridge (n : ℕ) (μ : ℝ) : Polynomial ℂ :=
  if μ = -1 then Polynomial.X + Polynomial.C ((n : ℂ)⁻¹) * Polynomial.X ^ n
  else Polynomial.X + ∑ k ∈ Finset.Icc 2 n,
    Polynomial.C (Complex.ofReal
      ((1 - ((k : ℝ) - 1) / n) *
         ∏ j ∈ Finset.Icc 1 (k - 1),
           Real.sin (Real.pi * (j + μ) / (n + μ)) /
             Real.sin (Real.pi * j / (n + μ)))) * Polynomial.X ^ k

def admissible (n : ℕ) (μ : ℝ) : Prop :=
  μ = -1 ∨ ∀ j ∈ Finset.Ico 1 n,
    (n : ℝ) + μ ≠ 0 ∧ Real.sin (Real.pi * j / (n + μ)) ≠ 0

def univalent (n : ℕ) (μ : ℝ) : Prop :=
  admissible n μ ∧ Set.InjOn (generalizedSuffridge n μ).eval {z | ‖z‖ < 1}

theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ a : ℝ, a < -1 ∧
      (∀ μ ∈ Set.Icc a 1, univalent n μ ∧
        ∀ z : ℂ, (generalizedSuffridge n μ).derivative.eval z = 0 → ‖z‖ = 1) ∧
      ∀ l r : ℝ, l ≤ a → 1 ≤ r →
        (∀ μ ∈ Set.Icc l r, univalent n μ) → l = a ∧ r = 1 := by sorry

end OMA.S_arxiv_2007_09255

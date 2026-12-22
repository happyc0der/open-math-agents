import OMAStatements.S_mo_116080

-- Problem: Action  of left $\mathbb{C}_q[SL_2]$-crossed modules
-- Upstream: formal-conjectures statements/mo-116080.lean:0 (declaration OMA.S_mo_116080.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)
-- Disproof: the displayed tables are not a C_q[SL_2]-module action, because b and c do not commute:
-- c e_a = mu e_b and b e_b = mu e_d give bc e_a = mu^2 e_d, while b e_a = mu e_c and c e_c = q mu e_d
-- give cb e_a = q mu^2 e_d. So bc = cb forces mu^2 (q - 1) = 0, impossible for q /= 0, 1, -1,
-- since mu = 1 - q^-2 vanishes only for q^2 = 1. The relation bc = cb holds in every convention for
-- C_q[SL_2] and for left and right actions alike. The lemma below covers every admissible q; the
-- disproof uses q = i, a primitive fourth root of unity.

open OMA.S_mo_116080

namespace OMAH116080

/-- For every admissible `q`, operators `B`, `C` on `V` that act on `e_a, e_b, e_c` as in the
displayed tables for `b` and `c` cannot commute: `bc ▷ e_a = μ² e_d` but `cb ▷ e_a = q μ² e_d`. -/
theorem bc_ne_cb (q : ℂ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (B C : Module.End ℂ V)
    (hB0 : B (e 0) = (1 - q⁻¹ ^ 2) • e 2) (hB1 : B (e 1) = (1 - q⁻¹ ^ 2) • e 3)
    (hC0 : C (e 0) = (1 - q⁻¹ ^ 2) • e 1) (hC2 : C (e 2) = (q * (1 - q⁻¹ ^ 2)) • e 3) :
    B * C ≠ C * B := by
  intro hBC
  have h1 := congrArg (fun T : Module.End ℂ V => T (e 0) 3) hBC
  simp only [Module.End.mul_apply, hB0, hC0, map_smul, hB1, hC2] at h1
  simp [e] at h1
  have hμ : (1 : ℂ) - (q ^ 2)⁻¹ = 0 := by
    rcases h1 with h | h
    · have h' : (1 - (q ^ 2)⁻¹) * (q - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd (sub_eq_zero.mp h'') hq1
    · exact h
  have hq2 : q ^ 2 = 1 := by
    have hinv := mul_inv_cancel₀ (pow_ne_zero 2 hq0)
    linear_combination q ^ 2 * hμ + hinv
  have hfac : (q - 1) * (q + 1) = 0 := by linear_combination hq2
  rcases mul_eq_zero.mp hfac with h | h
  · exact hq1 (by linear_combination h)
  · exact hqm1 (by linear_combination h)

end OMAH116080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI1 : Complex.I ≠ 1 := by simp [Complex.ext_iff]
  have hIm1 : Complex.I ≠ -1 := by simp [Complex.ext_iff]
  obtain ⟨A, B, C, D, h⟩ := h Complex.I hI0 hI1 hIm1
  dsimp only at h
  obtain ⟨⟨-, -, -, -, hB0, hB1, -, -, hC0, -, hC2, -, -, -, -, -⟩, ⟨-, -, -, -, hBC, -, -⟩⟩ := h
  exact OMAH116080.bc_ne_cb Complex.I hI0 hI1 hIm1 B C hB0 hB1 hC0 hC2 hBC

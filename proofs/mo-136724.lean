import OMAStatements.S_mo_136724

-- Problem: Discrete Isoperimetric Problem in the Hyperbolic Plane
-- Upstream: formal-conjectures statements/mo-136724.lean:0 (declaration OMA.S_mo_136724.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)
-- Disproof: g = 2, mu = (24, 3, ..., 3) (n = 13), alpha = (4 pi - 12 eps, eps, ..., eps), eps = 6e-12.
-- The 24-gon of area almost 4 pi plus twelve tiny triangles has total perimeter below 18.44,
-- while the right-angled regular 12-gon has perimeter 24 arcosh((1 + sqrt 3)/2) > 18.84.

open Real

namespace OMAH136724

lemma arcosh_le_of (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) (h : x ≤ 1 + c ^ 2 / 2) :
    Real.arcosh x ≤ c := by
  have hcosh : 1 + c ^ 2 / 2 ≤ Real.cosh c := by
    have h2 : Real.cosh c = Real.cosh (2 * (c / 2)) := by ring_nf
    rw [h2, Real.cosh_two_mul, Real.cosh_sq]
    have hs : c / 2 ≤ Real.sinh (c / 2) := Real.self_le_sinh_iff.mpr (by linarith)
    nlinarith
  calc Real.arcosh x ≤ Real.arcosh (Real.cosh c) :=
        (Real.arcosh_le_arcosh hx (Real.cosh_pos c)).mpr (h.trans hcosh)
    _ = c := Real.arcosh_cosh hc

lemma le_arcosh_of (y c : ℝ) (hc : 0 ≤ c) (h : Real.cosh c ≤ y) : c ≤ Real.arcosh y := by
  have hy : 0 < y := lt_of_lt_of_le (Real.cosh_pos c) h
  calc c = Real.arcosh (Real.cosh c) := (Real.arcosh_cosh hc).symm
    _ ≤ Real.arcosh y := (Real.arcosh_le_arcosh (Real.cosh_pos c) hy).mpr h

lemma rhs_ge : (18.84 : ℝ) ≤ 24 * Real.arcosh (Real.cos (π / 12) / Real.cos (π / 4)) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hc12 : 0.965546875 ≤ Real.cos (π / 12) := by
    have := Real.one_sub_sq_div_two_le_cos (x := π / 12)
    nlinarith
  have hs2 : Real.sqrt 2 < 1.414214 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2' : 0 < Real.sqrt 2 := by positivity
  have hratio : 1.3654 ≤ Real.cos (π / 12) / Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four, le_div_iff₀ (by positivity)]
    linarith
  have hcosh : Real.cosh 0.785 ≤ 1.3654 := by
    have h1 := Real.cosh_le_exp_half_sq 0.785
    have h2 : Real.exp ((0.785:ℝ) ^ 2 / 2) ≤ 1.3621 := by
      have := Real.exp_bound' (x := (0.785:ℝ) ^ 2 / 2) (by norm_num) (by norm_num) (n := 3)
        (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    linarith
  have := le_arcosh_of _ 0.785 (by norm_num) (hcosh.trans hratio)
  linarith

lemma big_bound (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    2 * (24:ℝ) * Real.arcosh (Real.cos (π / 24) / Real.cos (π / 24 + (4 * π - 12 * e) / (2 * 24)))
      ≤ 48 * 0.384 := by
  have hx : π / 24 + (4 * π - 12 * e) / (2 * 24) = π / 8 - e / 4 := by ring
  rw [hx]
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hc8 : Real.cos (π / 8) ≤ Real.cos (π / 8 - e / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc8v : 0.9238 ≤ Real.cos (π / 8) := by
    rw [Real.cos_pi_div_eight]
    have h1 : 1.41362576 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2 : 1.8476 ≤ Real.sqrt (2 + Real.sqrt 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
    linarith
  have hc24 : Real.cos (π / 24) ≤ 0.9914568 := by
    have hpos : (0:ℝ) < π / 24 := by positivity
    have hb := Real.cos_bound (x := π / 24) (by rw [abs_of_pos hpos]; linarith)
    rw [abs_of_pos hpos] at hb
    have hb2 := (abs_le.mp hb).2
    have hp2 : (3.14 / 24 : ℝ) ^ 2 ≤ (π / 24) ^ 2 := by gcongr
    have hp4 : (π / 24) ^ 4 ≤ (3.15 / 24 : ℝ) ^ 4 := by gcongr
    nlinarith
  have hpos24 : 0 < Real.cos (π / 24) := by
    have := Real.one_sub_sq_div_two_le_cos (x := π / 24)
    nlinarith
  have hratio : Real.cos (π / 24) / Real.cos (π / 8 - e / 4) ≤ 1 + 0.384 ^ 2 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    norm_num
    linarith
  have hpos : 0 < Real.cos (π / 24) / Real.cos (π / 8 - e / 4) := div_pos hpos24 (by linarith)
  have := arcosh_le_of _ 0.384 hpos (by norm_num) hratio
  linarith

lemma tri_bound (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 6 / 10 ^ 12) :
    2 * (3:ℝ) * Real.arcosh (Real.cos (π / 3) / Real.cos (π / 3 + e / (2 * 3)))
      ≤ 6 * (1 / 10 ^ 5) := by
  have hd0 : 0 ≤ e / (2 * 3) := by positivity
  have hd1 : e / (2 * 3) ≤ 1 / 10 ^ 12 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  set d := e / (2 * 3) with hd
  have hcos : Real.cos (π / 3 + d) = 1 / 2 * Real.cos d - Real.sqrt 3 / 2 * Real.sin d := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hcd : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
  have hsd : Real.sin d ≤ d := Real.sin_le hd0
  have hs30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hm : Real.sqrt 3 / 2 * Real.sin d ≤ Real.sqrt 3 / 2 * d :=
    mul_le_mul_of_nonneg_left hsd (by positivity)
  have hlow : 1 / 2 - 2 * d ≤ Real.cos (π / 3 + d) := by
    rw [hcos]
    nlinarith
  have hpos : 0 < Real.cos (π / 3 + d) := by
    have : (0:ℝ) < 1 / 2 - 2 * d := by
      have : (1:ℝ) / 10 ^ 12 < 1 / 8 := by norm_num
      linarith
    linarith
  have hratio : Real.cos (π / 3) / Real.cos (π / 3 + d) ≤ 1 + (1 / 10 ^ 5) ^ 2 / 2 := by
    rw [Real.cos_pi_div_three, div_le_iff₀ hpos]
    nlinarith
  have hpos2 : 0 < Real.cos (π / 3) / Real.cos (π / 3 + d) := by
    rw [Real.cos_pi_div_three]; positivity
  have := arcosh_le_of _ (1 / 10 ^ 5) hpos2 (by positivity) hratio
  linarith


def μ0 : Fin 13 → ℕ := fun j => if j = 0 then 24 else 3

noncomputable def α0 : Fin 13 → ℝ :=
  fun j => if j = 0 then 4 * Real.pi - 12 * (6 / 10 ^ 12) else 6 / 10 ^ 12

lemma sum_mu : (∑ j : Fin 13, (μ0 j : ℝ)) = 60 := by
  rw [Fin.sum_univ_succ]
  simp [μ0, Fin.succ_ne_zero]
  norm_num

lemma sum_alpha : (∑ j : Fin 13, α0 j) = 4 * Real.pi := by
  rw [Fin.sum_univ_succ]
  simp [α0, Fin.succ_ne_zero]

lemma sum_perim : OMA.S_mo_136724.polygonPerimeterSum μ0 α0 =
    OMA.S_mo_136724.regularHyperbolicPolygonPerimeter 24 (4 * π - 12 * (6 / 10 ^ 12)) +
      12 * OMA.S_mo_136724.regularHyperbolicPolygonPerimeter 3 (6 / 10 ^ 12) := by
  unfold OMA.S_mo_136724.polygonPerimeterSum
  rw [Fin.sum_univ_succ]
  simp [μ0, α0, Fin.succ_ne_zero]

lemma rhs_eq : OMA.S_mo_136724.rightAngledRegularHyperbolicPolygonPerimeter (8 * 2 - 4) 2 =
    24 * Real.arcosh (Real.cos (π / 12) / Real.cos (π / 4)) := by
  unfold OMA.S_mo_136724.rightAngledRegularHyperbolicPolygonPerimeter
    OMA.S_mo_136724.regularHyperbolicPolygonPerimeter OMA.S_mo_136724.hyperbolicClosedSurfaceArea
  have h1 : ((8 * 2 - 4 : ℕ) : ℝ) = 12 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1, h3]
  have h2 : π / 12 + 2 * π * (2 * 2 - 2) / (2 * 12) = π / 4 := by ring
  rw [h2]
  ring

lemma perim24_le : OMA.S_mo_136724.regularHyperbolicPolygonPerimeter 24 (4 * π - 12 * (6 / 10 ^ 12))
    ≤ 48 * 0.384 := by
  unfold OMA.S_mo_136724.regularHyperbolicPolygonPerimeter
  simp only [Nat.cast_ofNat]
  exact big_bound _ (by norm_num) (by norm_num)

lemma perim3_le : OMA.S_mo_136724.regularHyperbolicPolygonPerimeter 3 (6 / 10 ^ 12)
    ≤ 6 * (1 / 10 ^ 5) := by
  unfold OMA.S_mo_136724.regularHyperbolicPolygonPerimeter
  simp only [Nat.cast_ofNat]
  exact tri_bound _ (by norm_num) (le_refl _)

end OMAH136724

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136724.main) := by
  intro h
  have hpi1 := Real.pi_gt_d2
  have hside : OMA.S_mo_136724.AdmissibleSideData 2 OMAH136724.μ0 := by
    refine ⟨le_refl 2, ?_, ?_⟩
    · intro j
      unfold OMAH136724.μ0
      split_ifs <;> norm_num
    · rw [OMAH136724.sum_mu]
      norm_num
  have hα : OMA.S_mo_136724.AdmissibleAreaVector OMAH136724.μ0
      (OMA.S_mo_136724.hyperbolicClosedSurfaceArea 2) OMAH136724.α0 := by
    refine ⟨?_, ?_⟩
    · intro j
      unfold OMAH136724.α0 OMAH136724.μ0
      split_ifs
      · constructor
        · norm_num
          linarith
        · push_cast
          linarith
      · constructor
        · norm_num
        · push_cast
          linarith
    · rw [OMAH136724.sum_alpha]
      unfold OMA.S_mo_136724.hyperbolicClosedSurfaceArea
      push_cast
      ring
  have key := h 2 OMAH136724.μ0 hside ⟨_, hα⟩
  have hlt : OMA.S_mo_136724.polygonPerimeterSum OMAH136724.μ0 OMAH136724.α0 < 18.84 := by
    rw [OMAH136724.sum_perim]
    have h1 := OMAH136724.perim24_le
    have h2 := OMAH136724.perim3_le
    norm_num at h1 h2 ⊢
    linarith
  have hR : (18.84 : ℝ) ≤
      OMA.S_mo_136724.rightAngledRegularHyperbolicPolygonPerimeter (8 * 2 - 4) 2 := by
    rw [OMAH136724.rhs_eq]
    exact OMAH136724.rhs_ge
  have hinf : OMA.S_mo_136724.perimeterInfimum OMAH136724.μ0
      (OMA.S_mo_136724.hyperbolicClosedSurfaceArea 2) < 18.84 := by
    unfold OMA.S_mo_136724.perimeterInfimum
    by_cases hb : BddBelow {p : ℝ | ∃ α : Fin 13 → ℝ,
        OMA.S_mo_136724.AdmissibleAreaVector OMAH136724.μ0
          (OMA.S_mo_136724.hyperbolicClosedSurfaceArea 2) α ∧
        p = OMA.S_mo_136724.polygonPerimeterSum OMAH136724.μ0 α}
    · exact lt_of_le_of_lt (csInf_le hb ⟨OMAH136724.α0, hα, rfl⟩) hlt
    · rw [Real.sInf_of_not_bddBelow hb]
      norm_num
  linarith

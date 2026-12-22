import OMAStatements.S_mo_446459

-- Problem: Topological obstruction for making a submanifold Lagrangian
-- Upstream: formal-conjectures statements/mo-446459.lean:0 (declaration OMA.S_mo_446459.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_446459
open scoped ContDiff

theorem no_wind (F Q : ℝ → ℂ) (c : ℂ) (hF : Continuous F) (hQ : Continuous Q)
    (hQs : ∀ t, Q t ∈ Complex.slitPlane)
    (hF2 : F (2 * Real.pi) = F 0) (hQ2 : Q (2 * Real.pi) = Q 0)
    (hexp : ∀ t, Complex.exp (F t) = c * Complex.exp (2 * t * Complex.I) * Q t) : False := by
  set g : ℝ → ℂ := fun t => F t - 2 * t * Complex.I - Complex.log (Q t) with hg
  have hgc : Continuous g := by
    exact (hF.sub (by fun_prop)).sub (hQ.clog hQs)
  have hexpg : ∀ t, Complex.exp (g t) = c := by
    intro t
    have hQ0 : Q t ≠ 0 := Complex.slitPlane_ne_zero (hQs t)
    simp only [hg, Complex.exp_sub, hexp t, Complex.exp_log hQ0]
    have : Complex.exp (2 * t * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hint : ∀ t, ∃ n : ℤ, g t = g 0 + n * (2 * Real.pi * Complex.I) := by
    intro t
    exact Complex.exp_eq_exp_iff_exists_int.mp (by rw [hexpg, hexpg])
  set h : ℝ → ℝ := fun t => (g t - g 0).im / (2 * Real.pi) with hh
  have hhc : Continuous h := by
    exact ((Complex.continuous_im.comp (hgc.sub continuous_const)).div_const _)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : h 0 = 0 := by simp [hh]
  have h2 : h (2 * Real.pi) = -2 := by
    simp only [hh, hg, hF2, hQ2]
    simp
    field_simp
  obtain ⟨t, ht, hteq⟩ : (-1/2 : ℝ) ∈ h '' Set.Icc 0 (2 * Real.pi) := by
    apply intermediate_value_Icc' (by positivity) hhc.continuousOn
    rw [h0, h2]; constructor <;> norm_num
  obtain ⟨n, hn⟩ := hint t
  have hn' : h t = n := by
    simp only [hh, hn]
    simp
  rw [hn'] at hteq
  have h3 : (2 * n : ℝ) = -1 := by linarith
  have h4 : (2 * n : ℤ) = -1 := by exact_mod_cast h3
  omega

theorem cont_log (w : ℂ → ℂ) (hw : Continuous w) (hne : ∀ z, w z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = w z := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨w, hw⟩ : C(ℂ, ℂ)) (a₀ := 0) (e₀ := Complex.log (w 0))
    (by simp [Complex.exp_log (hne 0)]) (fun a => by simpa using hne a)
  exact ⟨F, F.continuous, fun z => congrFun hF z⟩

noncomputable def stereo (z : ℂ) : Sphere :=
  ⟨(((2 / (1 + Complex.normSq z) : ℝ) : ℂ) * z, (Complex.normSq z - 1) / (Complex.normSq z + 1)), by
    have h1 : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
    have h2 : 0 < Complex.normSq z + 1 := by linarith [Complex.normSq_nonneg z]
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    field_simp
    ring⟩

theorem stereo_continuous : Continuous stereo := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.mul
    · apply Complex.continuous_ofReal.comp
      exact continuous_const.div (continuous_const.add Complex.continuous_normSq)
        (fun z => (by linarith [Complex.normSq_nonneg z] : (0:ℝ) < 1 + Complex.normSq z).ne')
    · exact continuous_id
  · exact (Complex.continuous_normSq.sub continuous_const).div
      (Complex.continuous_normSq.add continuous_const)
      (fun z => (by linarith [Complex.normSq_nonneg z] : (0:ℝ) < Complex.normSq z + 1).ne')

theorem stereo_tangent (z : ℂ) (u : ℂ × ℝ) (h : dot (stereo z).val u = 0) :
    2 * (z.re * u.1.re + z.im * u.1.im) + (Complex.normSq z - 1) * u.2 = 0 := by
  simp only [dot, stereo] at h
  have h1 : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have h2 : 0 < Complex.normSq z + 1 := by linarith [Complex.normSq_nonneg z]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h
  field_simp at h
  have key : (Complex.normSq z + 1) * (2 * (z.re * u.1.re + z.im * u.1.im) +
      (Complex.normSq z - 1) * u.2) = 0 := by linear_combination h
  exact (mul_eq_zero.mp key).resolve_left (ne_of_gt h2)

theorem hairy_ball : ¬ ∃ V : Sphere → Ambient, Continuous V ∧ ∀ p, Tangent p (V p) ∧ V p ≠ 0 := by
  rintro ⟨V, hVc, hV⟩
  set a : ℂ → ℂ := fun z => (V (stereo z)).1.1 with ha
  set b : ℂ → ℝ := fun z => (V (stereo z)).1.2 with hb
  have hac : Continuous a :=
    continuous_fst.comp (continuous_fst.comp (hVc.comp stereo_continuous))
  have hbc : Continuous b :=
    continuous_snd.comp (continuous_fst.comp (hVc.comp stereo_continuous))
  have htan : ∀ z, 2 * (z.re * (a z).re + z.im * (a z).im) + (Complex.normSq z - 1) * b z = 0 :=
    fun z => stereo_tangent z _ (hV (stereo z)).1.2
  set w : ℂ → ℂ := fun z => a z + z * (b z : ℂ) with hw
  have hwc : Continuous w := hac.add (continuous_id.mul (Complex.continuous_ofReal.comp hbc))
  have hwne : ∀ z, w z ≠ 0 := by
    intro z hz
    have hre : (a z).re + z.re * b z = 0 := by
      have := congrArg Complex.re hz
      simpa [hw] using this
    have him : (a z).im + z.im * b z = 0 := by
      have := congrArg Complex.im hz
      simpa [hw] using this
    have hb0 : b z = 0 := by
      have h1 := htan z
      rw [Complex.normSq_apply] at h1
      have h4 : (z.re * z.re + z.im * z.im + 1) * b z = 0 := by
        linear_combination (-1 : ℝ) * h1 + 2 * z.re * hre + 2 * z.im * him
      have h5 : z.re * z.re + z.im * z.im + 1 ≠ 0 :=
        (by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im] : (0:ℝ) < _).ne'
      exact (mul_eq_zero.mp h4).resolve_left h5
    have ha0 : a z = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]; rw [hb0] at hre; linarith
      · simp only [Complex.zero_im]; rw [hb0] at him; linarith
    apply (hV (stereo z)).2
    have h2 := (hV (stereo z)).1.1
    exact Prod.ext (Prod.ext ha0 hb0) h2
  obtain ⟨L, hLc, hL⟩ := cont_log w hwc hwne
  -- the north pole
  set n : Sphere := ⟨(0, 1), by simp⟩ with hn
  set a0 : ℂ := (V n).1.1 with ha0
  have hVn2 : (V n).1.2 = 0 := by
    have h := (hV n).1.2
    simpa [dot, hn] using h
  have ha0ne : a0 ≠ 0 := by
    intro h0
    apply (hV n).2
    exact Prod.ext (Prod.ext h0 hVn2) (hV n).1.1
  have ha0pos : 0 < ‖a0‖ := norm_pos_iff.mpr ha0ne
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuous_iff.mp hVc n (‖a0‖ / 4) (by positivity)
  set R : ℝ := 3 + 2 / δ with hR
  have hRδ' : 0 < 2 / δ := by positivity
  have hR3 : 3 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRδ : 2 / R < δ := by
    rw [div_lt_iff₀ hR0]
    have : 2 = (2 / δ) * δ := by field_simp
    nlinarith
  have hclose : ∀ u : ℂ, ‖u‖ = R → ‖a u - a0‖ < ‖a0‖ / 4 := by
    intro u hu
    have hN : Complex.normSq u = R ^ 2 := by rw [Complex.normSq_eq_norm_sq, hu]
    have hd : dist (stereo u) n < δ := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      simp only [stereo, hn, hN]
      apply max_lt
      · rw [dist_zero_right, norm_mul, Complex.norm_real, hu, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        calc 2 / (1 + R ^ 2) * R < 2 / R := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) hR0]
              nlinarith
          _ < δ := hRδ
      · rw [Real.dist_eq]
        have e : (R ^ 2 - 1) / (R ^ 2 + 1) - 1 = -(2 / (R ^ 2 + 1)) := by
          field_simp
          ring
        rw [e, abs_neg, abs_of_pos (by positivity)]
        calc 2 / (R ^ 2 + 1) < 2 / R := by
              rw [div_lt_div_iff₀ (by positivity) hR0]
              nlinarith
          _ < δ := hRδ
    have h1 := hδV (stereo u) hd
    calc ‖a u - a0‖ = dist (a u) a0 := (dist_eq_norm _ _).symm
      _ ≤ dist (V (stereo u)) (V n) := by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact le_trans (le_max_left _ _) (le_max_left _ _)
      _ < ‖a0‖ / 4 := h1
  -- the key identity
  have hkey : ∀ u : ℂ, ((Complex.normSq u - 1 : ℝ) : ℂ) * w u =
      -(a u + u ^ 2 * (starRingEnd ℂ) (a u)) := by
    intro u
    have h1 := htan u
    rw [Complex.normSq_apply] at h1 ⊢
    apply Complex.ext
    · simp [hw, pow_two, Complex.mul_re, Complex.mul_im]
      linear_combination u.re * h1
    · simp [hw, pow_two, Complex.mul_re, Complex.mul_im]
      linear_combination u.im * h1
  set z : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (t * Complex.I) with hz
  have hzc : Continuous z :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hznorm : ∀ t, ‖z t‖ = R := by
    intro t
    simp only [hz, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs,
      abs_of_pos hR0, mul_one]
  have hz0 : ∀ t, z t ≠ 0 := by
    intro t h
    have := hznorm t
    rw [h, norm_zero] at this
    linarith
  have hz2pi : z (2 * Real.pi) = z 0 := by
    simp only [hz]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  have hca0 : (starRingEnd ℂ) a0 ≠ 0 := by
    rwa [map_ne_zero]
  set Q' : ℂ → ℂ := fun u => (starRingEnd ℂ) (a u) / (starRingEnd ℂ) a0 +
    a u / (u ^ 2 * (starRingEnd ℂ) a0) with hQ'
  have hQc : Continuous (fun t => Q' (z t)) := by
    apply Continuous.add
    · exact (Complex.continuous_conj.comp (hac.comp hzc)).div_const _
    · exact (hac.comp hzc).div ((hzc.pow 2).mul continuous_const)
        (fun t => mul_ne_zero (pow_ne_zero 2 (hz0 t)) hca0)
  have hQ1 : ∀ t, ‖Q' (z t) - 1‖ < 1 := by
    intro t
    have hc := hclose (z t) (hznorm t)
    have e : Q' (z t) - 1 = (starRingEnd ℂ) (a (z t) - a0) / (starRingEnd ℂ) a0 +
        a (z t) / (z t ^ 2 * (starRingEnd ℂ) a0) := by
      simp only [hQ', map_sub]
      field_simp
      ring
    rw [e]
    have hn1 : ‖a (z t)‖ ≤ ‖a0‖ + ‖a (z t) - a0‖ := by
      have := norm_add_le a0 (a (z t) - a0)
      simpa using this
    calc _ ≤ ‖(starRingEnd ℂ) (a (z t) - a0) / (starRingEnd ℂ) a0‖ +
          ‖a (z t) / (z t ^ 2 * (starRingEnd ℂ) a0)‖ := norm_add_le _ _
      _ = ‖a (z t) - a0‖ / ‖a0‖ + ‖a (z t)‖ / (R ^ 2 * ‖a0‖) := by
          simp only [norm_div, norm_mul, norm_pow, Complex.norm_conj, hznorm]
      _ < 1 := by
          rw [div_add_div _ _ (ne_of_gt ha0pos) (by positivity), div_lt_one (by positivity)]
          have hy : ‖a (z t)‖ < 5 * ‖a0‖ / 4 := by linarith
          have hR9 : 9 ≤ R ^ 2 := by nlinarith
          have hRm : 0 < R ^ 2 * ‖a0‖ := by positivity
          nlinarith [mul_pos (sub_pos.mpr hc) hRm, mul_pos ha0pos (sub_pos.mpr hy),
            mul_nonneg (sub_nonneg.mpr hR9) (sq_nonneg ‖a0‖), sq_nonneg ‖a0‖]
  have hQs : ∀ t, Q' (z t) ∈ Complex.slitPlane := by
    intro t
    have := Complex.mem_slitPlane_of_norm_lt_one (hQ1 t)
    simpa using this
  set c : ℂ := -(starRingEnd ℂ) a0 * (R : ℂ) ^ 2 / ((R : ℂ) ^ 2 - 1) with hc
  have hR2 : (R : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (R ^ 2 - 1 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have hexp : ∀ t, Complex.exp (L (z t)) = c * Complex.exp (2 * t * Complex.I) * Q' (z t) := by
    intro t
    rw [hL]
    have hN : Complex.normSq (z t) = R ^ 2 := by rw [Complex.normSq_eq_norm_sq, hznorm]
    have hk := hkey (z t)
    rw [hN] at hk
    have hE : Complex.exp (2 * t * Complex.I) = Complex.exp (t * Complex.I) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      ring_nf
    have hzt : z t = (R : ℂ) * Complex.exp (t * Complex.I) := rfl
    have hEne : Complex.exp (t * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hR0' : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    have hw' : w (z t) = -(a (z t) + z t ^ 2 * (starRingEnd ℂ) (a (z t))) / ((R : ℂ) ^ 2 - 1) := by
      rw [eq_div_iff hR2, mul_comm]
      push_cast at hk
      exact hk
    rw [hw', hE, hc, hQ']
    simp only
    rw [hzt]
    field_simp
    ring
  exact no_wind (fun t => L (z t)) (fun t => Q' (z t)) c (hLc.comp hzc) hQc hQs
    (by simp only [hz2pi]) (by simp only [hz2pi]) hexp

noncomputable def phi0 : Ambient →L[ℝ] (Ambient →L[ℝ] ℝ) :=
  ((Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ))).smulRight
    (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ)))) +
  (((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℝ)).smulRight
    (ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℝ))

noncomputable def sig0 : TwoForm :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Ambient) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp phi0)

theorem sig0_apply (u v : Ambient) : pairing sig0 u v =
    u.1.1.re * v.1.1.im + u.1.2 * v.2 - (v.1.1.re * u.1.1.im + v.1.2 * u.2) := by
  simp [pairing, sig0, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    phi0, Fin.removeNth_apply]
  ring

theorem part1 : ∃ σ : Ambient → TwoForm,
    ContDiff ℝ ∞ σ ∧ (∀ x, extDeriv σ x = 0) ∧ ∀ x, Nondegenerate (σ x) := by
  refine ⟨fun _ => sig0, contDiff_const, fun x => ?_, fun x => ?_⟩
  · simp [extDeriv]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Ambient ℝ)
  · intro u hu
    have h1 := hu ((1, 0), 0)
    have h2 := hu ((Complex.I, 0), 0)
    have h3 := hu ((0, 1), 0)
    have h4 := hu ((0, 0), 1)
    simp only [sig0_apply] at h1 h2 h3 h4
    simp at h1 h2 h3 h4
    refine Prod.ext (Prod.ext (Complex.ext ?_ ?_) ?_) ?_
    · simpa using h2
    · simpa using h1
    · simpa using h4
    · simpa using h3

theorem sphere_eq (p : Sphere) :
    p.val.1.re * p.val.1.re + p.val.1.im * p.val.1.im + p.val.2 ^ 2 = 1 := by
  have := p.2
  rw [Complex.normSq_apply] at this
  linarith

theorem part2 : ∀ p : Sphere, ∀ v : Ambient, ∃! c : ℝ × ℝ,
    Tangent p (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient))) := by
  intro p v
  have hp := sphere_eq p
  refine ⟨(dot p.val v.1, v.2), ⟨?_, ?_⟩, ?_⟩
  · simp
  · simp only [dot]
    simp
    linear_combination (-(p.val.1.re * v.1.1.re + p.val.1.im * v.1.1.im + p.val.2 * v.1.2)) * hp
  · rintro ⟨c1, c2⟩ ⟨h1, h2⟩
    simp at h1
    simp only [dot] at h2
    simp at h2
    refine Prod.ext ?_ ?_
    · simp only [dot]
      linear_combination (-1 : ℝ) * h2 - c1 * hp
    · simp only
      linarith

theorem pairing_add_left (σ : TwoForm) (u u' w : Ambient) :
    pairing σ (u + u') w = pairing σ u w + pairing σ u' w := by
  have h := σ.map_update_add ![u, w] 0 u u'
  have e : ∀ x : Ambient, Function.update ![u, w] 0 x = ![x, w] := by
    intro x; funext i; fin_cases i <;> simp
  rw [e, e, e] at h
  exact h

theorem pairing_add_right (σ : TwoForm) (u w w' : Ambient) :
    pairing σ u (w + w') = pairing σ u w + pairing σ u w' := by
  have h := σ.map_update_add ![u, w] 1 w w'
  have e : ∀ x : Ambient, Function.update ![u, w] 1 x = ![u, x] := by
    intro x; funext i; fin_cases i <;> simp
  rw [e, e, e] at h
  exact h

theorem pairing_smul_left (σ : TwoForm) (c : ℝ) (u w : Ambient) :
    pairing σ (c • u) w = c * pairing σ u w := by
  have h := σ.map_update_smul ![u, w] 0 c u
  have e : ∀ x : Ambient, Function.update ![u, w] 0 x = ![x, w] := by
    intro x; funext i; fin_cases i <;> simp
  rw [e, e] at h
  simp only [smul_eq_mul] at h
  exact h

theorem pairing_smul_right (σ : TwoForm) (c : ℝ) (u w : Ambient) :
    pairing σ u (c • w) = c * pairing σ u w := by
  have h := σ.map_update_smul ![u, w] 1 c w
  have e : ∀ x : Ambient, Function.update ![u, w] 1 x = ![u, x] := by
    intro x; funext i; fin_cases i <;> simp
  rw [e, e] at h
  simp only [smul_eq_mul] at h
  exact h

theorem pairing_self (σ : TwoForm) (u : Ambient) : pairing σ u u = 0 :=
  σ.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

theorem pairing_swap (σ : TwoForm) (u v : Ambient) : pairing σ u v = - pairing σ v u := by
  have h := pairing_self σ (u + v)
  rw [pairing_add_left, pairing_add_right, pairing_add_right, pairing_self, pairing_self] at h
  linarith

theorem pairing_sub_left (σ : TwoForm) (u u' w : Ambient) :
    pairing σ (u - u') w = pairing σ u w - pairing σ u' w := by
  have h := pairing_add_left σ (u - u') u' w
  rw [sub_add_cancel] at h
  linarith

theorem tangent_decomp (p : Sphere) (w : Ambient) :
    Tangent p (w - (dot p.val w.1) • ((p.val, 0) : Ambient) - w.2 • (((0, 0), 1) : Ambient)) := by
  have hp := sphere_eq p
  constructor
  · simp
  · simp only [dot]
    simp
    linear_combination (-(p.val.1.re * w.1.1.re + p.val.1.im * w.1.1.im + p.val.2 * w.1.2)) * hp

theorem exists_tangent_ne (p : Sphere) : ∃ t, Tangent p t ∧ t ≠ 0 := by
  by_cases h : p.val.1 = 0
  · refine ⟨((1, 0), 0), ⟨rfl, ?_⟩, ?_⟩
    · simp [dot, h]
    · intro h'
      have := congrArg (fun x : Ambient => x.1.1.re) h'
      simp at this
  · refine ⟨((Complex.I * p.val.1, 0), 0), ⟨rfl, ?_⟩, ?_⟩
    · simp [dot]
      ring
    · intro h'
      have := congrArg (fun x : Ambient => x.1.1) h'
      simp at this
      exact h this

theorem pointwise (p : Sphere) (B : TwoForm) (hnd : Nondegenerate B)
    (hiso : ∀ u v, Tangent p u → Tangent p v → pairing B u v = 0)
    (hn2 : ∀ t, Tangent p t → pairing B t ((0, 0), 1) = 0) : False := by
  obtain ⟨t0, ht0, ht0ne⟩ := exists_tangent_ne p
  have hdec : ∀ w : Ambient, w = (w - (dot p.val w.1) • ((p.val, 0) : Ambient) -
      w.2 • (((0, 0), 1) : Ambient)) + (dot p.val w.1) • ((p.val, 0) : Ambient) +
      w.2 • (((0, 0), 1) : Ambient) := by
    intro w; abel
  have h1 : ∀ w, pairing B t0 w = dot p.val w.1 * pairing B t0 ((p.val, 0) : Ambient) := by
    intro w
    have e := congrArg (pairing B t0) (hdec w)
    rw [e, pairing_add_right, pairing_add_right, pairing_smul_right, pairing_smul_right,
      hiso _ _ ht0 (tangent_decomp p w), hn2 _ ht0]
    ring
  have h2 : ∀ w, pairing B (((0, 0), 1) : Ambient) w =
      dot p.val w.1 * pairing B (((0, 0), 1) : Ambient) ((p.val, 0) : Ambient) := by
    intro w
    have e := congrArg (pairing B (((0, 0), 1) : Ambient)) (hdec w)
    rw [e, pairing_add_right, pairing_add_right, pairing_smul_right, pairing_smul_right,
      pairing_swap B _ (w - _ - _), hn2 _ (tangent_decomp p w), pairing_self]
    ring
  set α := pairing B (((0, 0), 1) : Ambient) ((p.val, 0) : Ambient) with hα
  set β := pairing B t0 ((p.val, 0) : Ambient) with hβ
  have hu : (α • t0 - β • (((0, 0), 1) : Ambient) : Ambient) = 0 := by
    apply hnd
    intro w
    rw [pairing_sub_left, pairing_smul_left, pairing_smul_left, h1, h2]
    ring
  have hβ0 : β = 0 := by
    have := congrArg Prod.snd hu
    simp [ht0.1] at this
    exact this
  have hα0 : α = 0 := by
    rw [hβ0, zero_smul, sub_zero] at hu
    rcases smul_eq_zero.mp hu with h | h
    · exact h
    · exact absurd h ht0ne
  have hn20 : (((0, 0), 1) : Ambient) = 0 := hnd _ (fun w => by rw [h2, hα0, mul_zero])
  have := congrArg Prod.snd hn20
  simp at this


theorem dot_sub_smul (p : Sphere) (x : ℂ × ℝ) (c : ℝ) :
    dot p.val (x - c • p.val) = dot p.val x - c := by
  have hp := sphere_eq p
  simp only [dot]
  simp
  linear_combination (-c) * hp

theorem part4 : ¬ ∃ σ : Sphere → TwoForm,
    Continuous σ ∧ (∀ p, Nondegenerate (σ p)) ∧
      ∀ p u v, Tangent p u → Tangent p v → pairing (σ p) u v = 0 := by
  rintro ⟨σ, hσc, hnd, hiso⟩
  have hc : ∀ x y : Ambient, Continuous fun p => pairing (σ p) x y :=
    fun x y => hσc.eval_const ![x, y]
  set W : Sphere → ℂ × ℝ := fun p =>
    ((pairing (σ p) (((1, 0), 0) : Ambient) (((0, 0), 1) : Ambient) : ℂ) +
      (pairing (σ p) (((Complex.I, 0), 0) : Ambient) (((0, 0), 1) : Ambient) : ℂ) * Complex.I,
     pairing (σ p) (((0, 1), 0) : Ambient) (((0, 0), 1) : Ambient)) with hW
  have hWc : Continuous W := by
    refine Continuous.prodMk ?_ (hc _ _)
    exact (Complex.continuous_ofReal.comp (hc _ _)).add
      ((Complex.continuous_ofReal.comp (hc _ _)).mul continuous_const)
  set V : Sphere → Ambient := fun p => (W p - (dot p.val (W p)) • p.val, 0) with hV
  apply hairy_ball
  refine ⟨V, ?_, fun p => ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · have hdot : Continuous fun p : Sphere => dot p.val (W p) := by
      simp only [dot]
      fun_prop
    exact Continuous.prodMk (hWc.sub (hdot.smul continuous_subtype_val)) continuous_const
  · show dot p.val (W p - (dot p.val (W p)) • p.val) = 0
    rw [dot_sub_smul]
    ring
  · intro hV0
    apply pointwise p (σ p) (hnd p) (hiso p)
    intro t ht
    have ht' : t = t.1.1.re • (((1, 0), 0) : Ambient) + t.1.1.im • (((Complex.I, 0), 0) : Ambient) +
        t.1.2 • (((0, 1), 0) : Ambient) := by
      refine Prod.ext (Prod.ext (Complex.ext ?_ ?_) ?_) ?_ <;> simp [ht.1]
    have hW0 : W p = (dot p.val (W p)) • p.val := by
      have := congrArg Prod.fst hV0
      exact sub_eq_zero.mp this
    rw [ht', pairing_add_left, pairing_add_left, pairing_smul_left, pairing_smul_left,
      pairing_smul_left]
    have e1 : pairing (σ p) (((1, 0), 0) : Ambient) (((0, 0), 1) : Ambient) = (W p).1.re := by
      simp [hW]
    have e2 : pairing (σ p) (((Complex.I, 0), 0) : Ambient) (((0, 0), 1) : Ambient) =
        (W p).1.im := by
      simp [hW]
    have e3 : pairing (σ p) (((0, 1), 0) : Ambient) (((0, 0), 1) : Ambient) = (W p).2 := by
      simp [hW]
    rw [e1, e2, e3]
    have h2 := ht.2
    have hd : (W p).1.re = dot p.val (W p) * p.val.1.re ∧ (W p).1.im = dot p.val (W p) * p.val.1.im ∧
        (W p).2 = dot p.val (W p) * p.val.2 := by
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [hW0]
        simp
      · conv_lhs => rw [hW0]
        simp
      · conv_lhs => rw [hW0]
        simp
    rw [hd.1, hd.2.1, hd.2.2]
    simp only [dot] at h2
    linear_combination (dot p.val (W p)) * h2


end OMA.S_mo_446459

theorem OMA.solution : type_of% @OMA.S_mo_446459.main := by
  exact ⟨OMA.S_mo_446459.part1, OMA.S_mo_446459.part2, OMA.S_mo_446459.hairy_ball,
    OMA.S_mo_446459.part4⟩

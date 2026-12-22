import OMAReductions.R_oeis_a143109_R1_H1_R1

-- Step oeis-a143109.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a143109.R1.H1.R1
-- Credit: @happyc0der
-- H1 := ∀ r : Bivariate, (∀ m, 0 ≤ r.coeff m) → r.coeff 0 = 0 →     (∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) →     ∃ q : ℕ → ℕ → ℝ,       q 0 0 = 1 ∧       (∀ a b, r.totalDegree ≤ a + b → q a b = 0) ∧       (∀ a b, q a b ≤ (Nat.choose (a + b) a : ℝ)) ∧       (∀ a b,         r.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =           (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +           (if a = 0 then 0 else q (a - 1) b) +           (if b = 0 then 0 else q a (b - 1)) - q a b) ∧       (∃ a b, a + b + 1 = r.totalDegree ∧ 0 < q a b) ∧       r.support.card =         (((Finset.range (r.totalDegree + 1)) ×ˢ             (Finset.range (r.totalDegree + 1))).filter fun z =>           z.1 + z.2 ≤ r.totalDegree ∧           0 <             (if z.1 = 0 ∧ z.2 = 0 then (1 : ℝ) else 0) +             (if z.1 = 0 then 0 else q (z.1 - 1) z.2) +             (if z.2 = 0 then 0 else q z.1 (z.2 - 1)) - q z.1 z.2).card

open MvPolynomial

namespace OMA.A143109H1

theorem dvd_sub_subst (p : MvPolynomial (Fin 2) ℝ) :
    (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℝ) ∣
      p - bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p n hp =>
    rw [map_mul, bind₁_X_right]
    have hn : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℝ) ∣
        X n - (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) n := by
      fin_cases n
      · simp
      · exact ⟨1, by simp; ring⟩
    have h : p * X n - bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) p *
          (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) n
        = (p - bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) p) * X n
          + bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) p *
            (X n - (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) n) := by ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem eval_subst (p : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    eval x (bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) p) = eval ![x 0, 1 - x 0] p := by
  change eval₂Hom (RingHom.id ℝ) x (bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) p) = _
  rw [eval₂Hom_bind₁]
  change eval _ p = _
  congr 2
  funext i
  fin_cases i <;> simp

theorem exists_factor (r : MvPolynomial (Fin 2) ℝ)
    (hline : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, r - 1 = (X 0 + X 1 - 1) * Q := by
  have h0 : bind₁ (![X 0, 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) (r - 1) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_subst, map_zero, map_sub, map_one, hline (x 0) (1 - x 0) (by ring), sub_self]
  obtain ⟨Q, hQ⟩ := dvd_sub_subst (r - 1)
  exact ⟨Q, by rw [h0, sub_zero] at hQ; exact hQ⟩

theorem efs_apply0 (a b : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 0 = a := by simp

theorem efs_apply1 (a b : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 1 = b := by simp

theorem efs_eq_zero_iff (a b : ℕ) :
    (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![a, b] ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i <;> simp

theorem efs_sub0 (a b : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) - Finsupp.single 0 1 =
      Finsupp.equivFunOnFinite.symm ![a - 1, b] := by
  ext i; fin_cases i <;> simp

theorem efs_sub1 (a b : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) - Finsupp.single 1 1 =
      Finsupp.equivFunOnFinite.symm ![a, b - 1] := by
  ext i; fin_cases i <;> simp

theorem efs_mem0 (a b : ℕ) :
    (0 : Fin 2) ∈ (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ).support ↔ a ≠ 0 := by
  rw [Finsupp.mem_support_iff, efs_apply0]

theorem efs_mem1 (a b : ℕ) :
    (1 : Fin 2) ∈ (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ).support ↔ b ≠ 0 := by
  rw [Finsupp.mem_support_iff, efs_apply1]

theorem coeff_identity (Q : MvPolynomial (Fin 2) ℝ) (a b : ℕ) :
    (1 + X 0 * Q + X 1 * Q - Q).coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =
      (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +
      (if a = 0 then 0 else Q.coeff (Finsupp.equivFunOnFinite.symm ![a - 1, b])) +
      (if b = 0 then 0 else Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b - 1])) -
      Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
  classical
  simp only [coeff_sub, coeff_add, coeff_one, coeff_X_mul', efs_mem0, efs_mem1, efs_sub0, efs_sub1,
    efs_eq_zero_iff]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem sum_efs (m : Fin 2 →₀ ℕ) : ∑ i ∈ m.support, m i = m 0 + m 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)]
  simp [Fin.sum_univ_two]

theorem finsum_efs (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum]
  exact sum_efs m

theorem efs_of (m : Fin 2 →₀ ℕ) : m = Finsupp.equivFunOnFinite.symm ![m 0, m 1] := by
  ext i; fin_cases i <;> simp

theorem totalDegree_line :
    (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := by
  apply le_antisymm
  · calc (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree
        ≤ max (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree
            (1 : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_sub _ _
      _ ≤ 1 := by
        rw [totalDegree_one]
        refine max_le ?_ (by norm_num)
        calc (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree
            ≤ max (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree
                (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_add _ _
          _ = 1 := by rw [totalDegree_X, totalDegree_X]; rfl
  · have hmem : (Finsupp.single (0 : Fin 2) 1) ∈ (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℝ).support := by
      have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h
        have h' := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
        simp at h'
      rw [mem_support_iff]
      simp [coeff_X, coeff_one, Finsupp.single_eq_single_iff, h01]
    have h := le_totalDegree hmem
    simpa using h

theorem totalDegree_sub_one (r : MvPolynomial (Fin 2) ℝ) :
    (r - 1).totalDegree = r.totalDegree := by
  apply le_antisymm
  · calc (r - 1).totalDegree ≤ max r.totalDegree (1 : MvPolynomial (Fin 2) ℝ).totalDegree :=
          totalDegree_sub _ _
      _ = r.totalDegree := by rw [totalDegree_one]; simp
  · calc r.totalDegree = ((r - 1) + 1).totalDegree := by rw [sub_add_cancel]
      _ ≤ max (r - 1).totalDegree (1 : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_add _ _
      _ = (r - 1).totalDegree := by rw [totalDegree_one]; simp

end OMA.A143109H1

open OMA.A143109H1

theorem OMA.solution : OMA.R_oeis_a143109_R1_H1_R1.H1 := by
  intro r hnon hzero hline
  obtain ⟨Q, hQ⟩ := exists_factor r hline
  have hr : r = 1 + X 0 * Q + X 1 * Q - Q := by linear_combination hQ
  have hcoeff : ∀ a b, r.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =
      (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +
      (if a = 0 then 0 else Q.coeff (Finsupp.equivFunOnFinite.symm ![a - 1, b])) +
      (if b = 0 then 0 else Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b - 1])) -
      Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
    intro a b
    rw [hr]
    exact coeff_identity Q a b
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have h1 : r = 1 := by rw [mul_zero, sub_eq_zero] at hQ; exact hQ
    rw [h1, coeff_one] at hzero
    simp at hzero
  have hXne : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have h' := totalDegree_line
    rw [h, totalDegree_zero] at h'
    exact absurd h' (by norm_num)
  have hdegQ : Q.totalDegree + 1 = r.totalDegree := by
    rw [← totalDegree_sub_one r, hQ, totalDegree_mul_of_isDomain hXne hQ0, totalDegree_line,
      add_comm]
  have hvan : ∀ a b, r.totalDegree ≤ a + b →
      Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) = 0 := by
    intro a b hab
    apply coeff_eq_zero_of_totalDegree_lt
    rw [sum_efs, efs_apply0, efs_apply1]
    omega
  have hq00 : Q.coeff (Finsupp.equivFunOnFinite.symm ![0, 0]) = 1 := by
    have h := hcoeff 0 0
    have h0 : (Finsupp.equivFunOnFinite.symm ![0, 0] : Fin 2 →₀ ℕ) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h0] at h ⊢
    rw [hzero] at h
    simp at h
    linarith
  have hbound : ∀ n, ∀ a b, a + b = n →
      Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) ≤ (Nat.choose (a + b) a : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hab
      have hc := hcoeff a b
      have hn := hnon (Finsupp.equivFunOnFinite.symm ![a, b])
      rcases a with _ | a <;> rcases b with _ | b
      · rw [hq00]; simp
      · have ih1 := ih b (by omega) 0 b (by simp)
        simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, and_false, false_and, if_false,
          if_true, true_and, and_true] at hc
        simp only [Nat.choose_zero_right, Nat.cast_one, zero_add] at ih1 ⊢
        linarith
      · have ih1 := ih a (by omega) a 0 (by simp)
        simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, and_false, false_and, if_false,
          if_true, true_and, and_true] at hc
        simp only [Nat.choose_self, Nat.cast_one, add_zero] at ih1 ⊢
        linarith
      · have ih1 := ih (a + (b + 1)) (by omega) a (b + 1) rfl
        have ih2 := ih ((a + 1) + b) (by omega) (a + 1) b rfl
        have hp : ((a + 1 + (b + 1)).choose (a + 1) : ℝ) =
            ((a + (b + 1)).choose a : ℝ) + ((a + 1 + b).choose (a + 1) : ℝ) := by
          have e1 : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by ring
          have e2 : a + (b + 1) = a + 1 + b := by ring
          rw [e1, Nat.choose_succ_succ', Nat.cast_add]
          rw [e2]
        simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, and_false, false_and, if_false,
          if_true, true_and, and_true] at hc
        rw [hp]
        linarith
  have htop : ∃ a b, a + b + 1 = r.totalDegree ∧
      0 < Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
    have hr0 : r ≠ 0 := by
      intro h
      have := hline 1 0 (by norm_num)
      rw [h] at this
      simp at this
    have hne : r.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
      exact hr0
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup r.support hne (fun s => s.sum fun _ e => e)
    have hd : r.totalDegree = m 0 + m 1 := by
      rw [totalDegree, hmax, finsum_efs]
    have hpos : 0 < r.coeff m := lt_of_le_of_ne (hnon m) (Ne.symm (mem_support_iff.mp hm))
    rw [efs_of m, hcoeff] at hpos
    have hq : Q.coeff (Finsupp.equivFunOnFinite.symm ![m 0, m 1]) = 0 := hvan _ _ (by omega)
    rw [hq] at hpos
    by_cases h0 : m 0 = 0
    · have h1 : m 1 ≠ 0 := by omega
      rw [if_neg (by omega), if_pos h0, if_neg h1] at hpos
      exact ⟨m 0, m 1 - 1, by omega, by linarith⟩
    · by_cases hq1 : 0 < Q.coeff (Finsupp.equivFunOnFinite.symm ![m 0 - 1, m 1])
      · exact ⟨m 0 - 1, m 1, by omega, hq1⟩
      · rw [not_lt] at hq1
        by_cases h1 : m 1 = 0
        · rw [if_neg (by omega), if_neg h0, if_pos h1] at hpos
          linarith
        · rw [if_neg (by omega), if_neg h0, if_neg h1] at hpos
          exact ⟨m 0, m 1 - 1, by omega, by linarith⟩
  have hcard : r.support.card =
      (((Finset.range (r.totalDegree + 1)) ×ˢ (Finset.range (r.totalDegree + 1))).filter fun z =>
          z.1 + z.2 ≤ r.totalDegree ∧
            0 < r.coeff (Finsupp.equivFunOnFinite.symm ![z.1, z.2])).card := by
    apply Finset.card_bij (fun m _ => (m 0, m 1))
    · intro m hm
      have hle := le_totalDegree hm
      rw [finsum_efs] at hle
      have hpos : 0 < r.coeff m := lt_of_le_of_ne (hnon m) (Ne.symm (mem_support_iff.mp hm))
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨by simp only; omega, by simp only; omega⟩, hle, ?_⟩
      simp only
      rw [← efs_of m]
      exact hpos
    · intro m1 _ m2 _ h
      simp only [Prod.mk.injEq] at h
      rw [efs_of m1, efs_of m2, h.1, h.2]
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨Finsupp.equivFunOnFinite.symm ![z.1, z.2], ?_, ?_⟩
      · rw [mem_support_iff]
        exact ne_of_gt hz.2.2
      · simp
  refine ⟨fun a b => Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]), hq00, hvan,
    fun a b => hbound (a + b) a b rfl, hcoeff, htop, ?_⟩
  beta_reduce
  rw [hcard]
  congr 1
  apply Finset.filter_congr
  intro z _
  rw [hcoeff z.1 z.2]

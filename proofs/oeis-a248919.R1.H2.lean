import OMAReductions.R_oeis_a248919_R1

-- Step oeis-a248919.R1.H2: hypothesis H2 of reduction oeis-a248919.R1
-- Credit: @happyc0der
-- H2 := ∀ B K : ℕ, ∃ a b : ℕ → ℕ, (       (∀ i < K, 0 < a i ∧ 0 < b i) ∧       (∀ i j : ℕ, i < j → j < K → a i * b j ≠ a j * b i) ∧       ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < K, ¬ q ∣ a i * x + b i) ∧     (∀ x i j : ℕ, 0 < x → i < j → j < K →       ∃ t : ℕ, B < t ∧ ((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3) = a j * x + b j) ∧     ∀ x i t : ℕ, 0 < x → i < K → 0 < t → t ≤ B →       ¬ (((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3)).Prime

namespace OMA.A248919H2

/-- E n v is v with n decimal threes appended. -/
def E (n v : ℕ) : ℕ := v * 10 ^ n + (10 ^ n - 1) / 3

lemma one_le_pow10 (n : ℕ) : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)

lemma pow10_mod9 (n : ℕ) : 10 ^ n % 9 = 1 := by
  rw [Nat.pow_mod]; norm_num

lemma key (n v : ℕ) : 3 * E n v + 1 = (3 * v + 1) * 10 ^ n := by
  unfold E
  have h9 := pow10_mod9 n
  have h1 := one_le_pow10 n
  rw [show (3 * v + 1) * 10 ^ n = 3 * (v * 10 ^ n) + 10 ^ n by ring]
  generalize v * 10 ^ n = w
  generalize 10 ^ n = P at *
  omega

lemma E_eq_iff {n v y : ℕ} : E n v = y ↔ 3 * y + 1 = (3 * v + 1) * 10 ^ n := by
  have := key n v
  constructor
  · rintro rfl; exact this
  · intro h; omega

lemma E_add (r s v : ℕ) : E s (E r v) = E (r + s) v := by
  rw [E_eq_iff, key, key, pow_add]; ring

lemma le_E (n v : ℕ) : v ≤ E n v := by
  have h1 := key n v
  have h2 : 3 * v + 1 ≤ (3 * v + 1) * 10 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  omega

lemma E_lt {n v w : ℕ} (h : v < w) : E n v < E n w := by
  have h1 := key n v
  have h2 := key n w
  have h3 : (3 * v + 1) * 10 ^ n < (3 * w + 1) * 10 ^ n :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  omega

lemma e_key (t : ℕ) : 3 * E t 1 + 1 = 4 * 10 ^ t := by
  rw [key]

lemma e_mod10 {t : ℕ} (ht : 1 ≤ t) : E t 1 % 10 = 3 := by
  have h := e_key t
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [pow_succ] at h
  omega

lemma e_mod3 (t : ℕ) : E t 1 % 3 = 1 := by
  have h := e_key t
  have h9 := pow10_mod9 t
  omega

lemma coprime10_e {t : ℕ} (ht : 1 ≤ t) : Nat.Coprime 10 (E t 1) := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec, e_mod10 ht]
  norm_num

lemma coprime3_e (t : ℕ) : Nat.Coprime 3 (E t 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  have := e_mod3 t
  omega

/-- The product of E t 1 over 1 ≤ t ≤ B. -/
def Aval (B : ℕ) : ℕ := ∏ t ∈ Finset.Icc 1 B, E t 1

lemma A_pos (B : ℕ) : 0 < Aval B := by
  unfold Aval
  apply Finset.prod_pos
  intro t _
  have h1 := e_key t
  have h2 := one_le_pow10 t
  omega

lemma coprime10_A (B : ℕ) : Nat.Coprime 10 (Aval B) := by
  unfold Aval
  apply Nat.Coprime.prod_right
  intro t ht
  rw [Finset.mem_Icc] at ht
  exact coprime10_e ht.1

lemma e_dvd_A {B t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ B) : E t 1 ∣ Aval B := by
  unfold Aval
  apply Finset.dvd_prod_of_mem (fun t => E t 1)
  rw [Finset.mem_Icc]; exact ⟨h1, h2⟩

/-- The spacing period. -/
def Tper (B : ℕ) : ℕ := (B + 1) * Nat.totient (Aval B)

lemma B_lt_T (B : ℕ) : B < Tper B := by
  unfold Tper
  have h : 0 < Nat.totient (Aval B) := Nat.totient_pos.mpr (A_pos B)
  calc B < B + 1 := by omega
    _ ≤ (B + 1) * Nat.totient (Aval B) := Nat.le_mul_of_pos_right _ h

lemma pow_T_modEq (B i : ℕ) : 10 ^ (i * Tper B) ≡ 1 [MOD Aval B] := by
  have h := Nat.ModEq.pow_totient (coprime10_A B)
  rw [show i * Tper B = Nat.totient (Aval B) * (i * (B + 1)) by unfold Tper; ring, pow_mul]
  simpa using h.pow (i * (B + 1))

lemma form_eq (A T i x : ℕ) : A * 10 ^ (i * T) * x + E (i * T) 1 = E (i * T) (A * x + 1) := by
  rw [eq_comm, E_eq_iff]
  have hk := key (i * T) 1
  linarith [hk]

lemma dvd_three_mul (e A x P Q V : ℕ) (hA : e ∣ A) (hP : e ∣ P - 1) (hP1 : 1 ≤ P)
    (hQ : 3 * e + 1 = 4 * Q) (hV : 3 * V + 1 = (3 * A * x + 4) * P * Q) : e ∣ 3 * V := by
  obtain ⟨R, rfl⟩ := hA
  obtain ⟨S, hS⟩ := hP
  have hS' : P = e * S + 1 := by omega
  subst hS'
  refine ⟨(3 * R * x * Q + 3) * (e * S + 1) + S, ?_⟩
  have hQ' : 4 * Q * (e * S) = (3 * e + 1) * (e * S) := by rw [hQ]
  linarith [hV, hQ, hQ']

theorem construction (B K A T : ℕ) (hApos : 0 < A) (hBT : B < T)
    (hdvd : ∀ t, 1 ≤ t → t ≤ B → E t 1 ∣ A)
    (hmod : ∀ i, 10 ^ (i * T) ≡ 1 [MOD A]) :
    ∃ a b : ℕ → ℕ, (
      (∀ i < K, 0 < a i ∧ 0 < b i) ∧
      (∀ i j : ℕ, i < j → j < K → a i * b j ≠ a j * b i) ∧
      ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < K, ¬ q ∣ a i * x + b i) ∧
    (∀ x i j : ℕ, 0 < x → i < j → j < K →
      ∃ t : ℕ, B < t ∧ ((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3) = a j * x + b j) ∧
    ∀ x i t : ℕ, 0 < x → i < K → 0 < t → t ≤ B →
      ¬ (((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3)).Prime := by
  have hT0 : 0 < T := by omega
  refine ⟨fun i => A * 10 ^ (i * T), fun i => E (i * T) 1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- positivity
    intro i _
    show 0 < A * 10 ^ (i * T) ∧ 0 < E (i * T) 1
    refine ⟨by positivity, ?_⟩
    have h1 := e_key (i * T)
    have h2 := one_le_pow10 (i * T)
    omega
  · -- the forms are pairwise non-proportional
    intro i j hij _ h
    change A * 10 ^ (i * T) * E (j * T) 1 = A * 10 ^ (j * T) * E (i * T) 1 at h
    have ki := e_key (i * T)
    have kj := e_key (j * T)
    have hlt : 10 ^ (i * T) < 10 ^ (j * T) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_right hij hT0)
    have e1 : A * 10 ^ (i * T) * (3 * E (j * T) 1 + 1)
        = A * 10 ^ (j * T) * (3 * E (i * T) 1 + 1) := by
      rw [ki, kj]; ring
    have e2 : A * 10 ^ (i * T) < A * 10 ^ (j * T) := Nat.mul_lt_mul_of_pos_left hlt hApos
    linarith [e1, e2, h]
  · -- admissibility
    intro q hq
    have hq1 := hq.one_lt
    by_cases hq3A : q ∣ 3 * A
    · refine ⟨0, fun i _ hdiv => ?_⟩
      change q ∣ A * 10 ^ (i * T) * 0 + E (i * T) 1 at hdiv
      rw [mul_zero, zero_add] at hdiv
      have kb := e_key (i * T)
      have hm3 := e_mod3 (i * T)
      have hq3 : q ∣ 3 := by
        rcases (Nat.Prime.dvd_mul hq).mp hq3A with h3 | hA'
        · exact h3
        · have hP : 10 ^ (i * T) ≡ 1 [MOD q] := Nat.ModEq.of_dvd hA' (hmod i)
          have hP' : q ∣ 10 ^ (i * T) - 1 := (Nat.modEq_iff_dvd' (one_le_pow10 _)).mp hP.symm
          have h1 := one_le_pow10 (i * T)
          have e3 : 3 * E (i * T) 1 = 4 * (10 ^ (i * T) - 1) + 3 := by omega
          have h4 : q ∣ 4 * (10 ^ (i * T) - 1) + 3 := by
            rw [← e3]; exact Dvd.dvd.mul_left hdiv 3
          exact (Nat.dvd_add_right (Dvd.dvd.mul_left hP' 4)).mp h4
      have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      subst hq3'
      omega
    · have hcop : Nat.Coprime (3 * A) q :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hq3A)
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime (4 * q - 4) hcop (by omega)
      have hdvd4 : q ∣ 3 * A * m + 4 := by
        have h1 : 3 * A * m + 4 ≡ 4 * q - 4 + 4 [MOD q] := Nat.ModEq.add_right 4 hm
        have h2 : 4 * q - 4 + 4 = 4 * q := by omega
        rw [h2] at h1
        exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q 4)))
      refine ⟨m, fun i _ hdiv => ?_⟩
      change q ∣ A * 10 ^ (i * T) * m + E (i * T) 1 at hdiv
      have kb := e_key (i * T)
      have e4 : 3 * (A * 10 ^ (i * T) * m + E (i * T) 1) + 1
          = (3 * A * m + 4) * 10 ^ (i * T) := by
        linarith [kb]
      have h5 : q ∣ 3 * (A * 10 ^ (i * T) * m + E (i * T) 1) + 1 := by
        rw [e4]; exact Dvd.dvd.mul_right hdvd4 _
      have h6 : q ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left hdiv 3)).mp h5
      exact hq.ne_one (Nat.dvd_one.mp h6)
  · -- later values extend earlier ones by more than B threes
    intro x i j _ hij _
    refine ⟨(j - i) * T, ?_, ?_⟩
    · calc B < T := hBT
        _ ≤ (j - i) * T := Nat.le_mul_of_pos_left T (by omega)
    · show E ((j - i) * T) (A * 10 ^ (i * T) * x + E (i * T) 1)
        = A * 10 ^ (j * T) * x + E (j * T) 1
      rw [form_eq, form_eq, E_add, ← add_mul, Nat.add_sub_cancel' hij.le]
  · -- every short extension is composite
    intro x i t hx _ ht htB hprime
    change (E t (A * 10 ^ (i * T) * x + E (i * T) 1)).Prime at hprime
    rw [form_eq] at hprime
    have hkV : 3 * E t (E (i * T) (A * x + 1)) + 1
        = (3 * A * x + 4) * 10 ^ (i * T) * 10 ^ t := by
      rw [key, key]; ring
    have hdA := hdvd t ht htB
    have hP : 10 ^ (i * T) ≡ 1 [MOD E t 1] := Nat.ModEq.of_dvd hdA (hmod i)
    have hP' : E t 1 ∣ 10 ^ (i * T) - 1 := (Nat.modEq_iff_dvd' (one_le_pow10 _)).mp hP.symm
    have h3V : E t 1 ∣ 3 * E t (E (i * T) (A * x + 1)) :=
      dvd_three_mul _ _ _ _ _ _ hdA hP' (one_le_pow10 _) (e_key t) hkV
    have hdvdV : E t 1 ∣ E t (E (i * T) (A * x + 1)) :=
      (Nat.Coprime.symm (coprime3_e t)).dvd_of_dvd_mul_left h3V
    have he1 : 1 < E t 1 := by
      have h10 : 10 ≤ 10 ^ t := by
        calc 10 = 10 ^ 1 := by norm_num
          _ ≤ 10 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      have := e_key t
      omega
    have heV : E t 1 < E t (E (i * T) (A * x + 1)) := by
      apply E_lt
      have h1 : 0 < A * x := Nat.mul_pos hApos hx
      have h2 := le_E (i * T) (A * x + 1)
      omega
    rcases hprime.eq_one_or_self_of_dvd (E t 1) hdvdV with h | h <;> omega

end OMA.A248919H2

theorem OMA.solution : OMA.R_oeis_a248919_R1.H2 := by
  unfold OMA.R_oeis_a248919_R1.H2
  intro B K
  exact OMA.A248919H2.construction B K (OMA.A248919H2.Aval B) (OMA.A248919H2.Tper B)
    (OMA.A248919H2.A_pos B) (OMA.A248919H2.B_lt_T B)
    (fun t h1 h2 => OMA.A248919H2.e_dvd_A h1 h2) (OMA.A248919H2.pow_T_modEq B)

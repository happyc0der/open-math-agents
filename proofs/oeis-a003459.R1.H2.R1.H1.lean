import OMAReductions.R_oeis_a003459_R1_H2_R1

-- Step oeis-a003459.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a003459.R1.H2.R1
-- Credit: @happyc0der

namespace OMA.Proof_oeis_a003459_R1_H2_R1_H1

theorem pos_perm {j k : ℕ} (hj : j ≤ k) (a b : ℕ) :
    (List.replicate j a ++ b :: List.replicate (k-j) a).Perm (b :: List.replicate k a) := by
  have e : j+(k-j)=k := by omega
  conv_rhs => rw [← e,List.replicate_add]
  exact List.perm_middle

theorem rep_id (m a : ℕ) : 9 * Nat.ofDigits (α := ℕ) 10 (List.replicate m a) + a = a * 10^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    calc 9 * (a + 10 * Nat.ofDigits (α := ℕ) 10 (List.replicate m a)) + a
        = 10 * (9 * Nat.ofDigits (α := ℕ) 10 (List.replicate m a) + a) := by ring
      _ = 10 * (a * 10^m) := by rw [ih]
      _ = a * (10^m * 10) := by ring

theorem N_id (a b k j : ℕ) (hj : j ≤ k) :
    9 * Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a) + 9 * a * 10^j + a
      = a * 10^(k+1) + 9 * b * 10^j := by
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, List.length_replicate]
  have h1 := rep_id j a
  have h2 := rep_id (k-j) a
  have e : 10^(k+1) = 10^j * 10^(k-j) * 10 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [e]
  generalize Nat.ofDigits (α := ℕ) 10 (List.replicate j a) = X at h1 ⊢
  generalize Nat.ofDigits (α := ℕ) 10 (List.replicate (k-j) a) = Y at h2 ⊢
  generalize 10^j = P at h1 ⊢
  generalize 10^(k-j) = Q at h2 ⊢
  have h1' : (9*X + a : ℤ) = a * P := by exact_mod_cast h1
  have h2' : (9*Y + a : ℤ) = a * Q := by exact_mod_cast h2
  have : ((9 * (X + P * (b + 10 * Y)) + 9 * a * P + a : ℕ) : ℤ) = ((a * (P * Q * 10) + 9 * b * P : ℕ) : ℤ) := by
    push_cast
    linear_combination h1' + 10 * P * h2'
  exact_mod_cast this

theorem N_ge (a b k j : ℕ) (hj : j ≤ k) (hk : 1 ≤ k) (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) :
    10^k ≤ Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a) := by
  have hid := N_id a b k j hj
  have hP : 10^j ≤ 10^k := Nat.pow_le_pow_right (by norm_num) hj
  have hT : 10 ≤ 10^k := by
    calc 10 = 10^1 := by norm_num
      _ ≤ 10^k := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_succ] at hid
  generalize Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a) = N at hid ⊢
  generalize 10^j = P at hid hP
  generalize 10^k = T at hid hP hT ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> omega

theorem lt_pow (k : ℕ) (hk : 1 ≤ k) : k + 2 < 10^k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num
    · have := ih h
      rw [pow_succ]
      omega

theorem slinko (k a b : ℕ) (hk : 1 ≤ k) (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hab : a ≠ b)
    (hprime : ∀ j ≤ k, (Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a)).Prime)
    (q : ℕ) (hq : q.Prime) (hq11 : 11 ≤ q) (hqn : q - 1 ≤ k + 1)
    (hprim : IsPrimitiveRoot (10 : ZMod q) (q-1)) : q - 1 ∣ k + 1 := by
  have := Fact.mk hq
  by_cases hz : (10 : ZMod q) ^ (k+1) = 1
  · exact (hprim.pow_eq_one_iff_dvd (k+1)).mp hz
  · exfalso
    have ha' : 1 ≤ a ∧ a ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
    have hb' : 1 ≤ b ∧ b ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    have h9 : (9 : ZMod q) ≠ 0 := by
      intro h
      have h' : ((9 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    have ha0 : (a : ZMod q) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hba : (b : ZMod q) - a ≠ 0 := by
      intro h
      have h' : (b : ZMod q) = a := sub_eq_zero.mp h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      exact hab h'.symm
    have h1z : (1 : ZMod q) - 10 ^ (k+1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hu : (a : ZMod q) * (1 - 10^(k+1)) / (9 * ((b : ZMod q) - a)) ≠ 0 :=
      div_ne_zero (mul_ne_zero ha0 h1z) (mul_ne_zero h9 hba)
    have hu1 := ZMod.pow_card_sub_one_eq_one hu
    have : NeZero (q-1) := ⟨by omega⟩
    obtain ⟨i, hi, hzi⟩ := hprim.eq_pow_of_pow_eq_one hu1
    have hik : i ≤ k := by omega
    have hid := N_id a b k i hik
    have hcast : (9 : ZMod q) * ((Nat.ofDigits (α := ℕ) 10 (List.replicate i a ++ b :: List.replicate (k-i) a) : ℕ) : ZMod q)
        + 9 * a * 10^i + a = a * 10^(k+1) + 9 * b * 10^i := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) hid
    have key : 9 * ((b : ZMod q) - a) * 10^i = a * (1 - 10^(k+1)) := by
      rw [hzi]; field_simp
    have hN0 : ((Nat.ofDigits (α := ℕ) 10 (List.replicate i a ++ b :: List.replicate (k-i) a) : ℕ) : ZMod q) = 0 := by
      have : (9 : ZMod q) * ((Nat.ofDigits (α := ℕ) 10 (List.replicate i a ++ b :: List.replicate (k-i) a) : ℕ) : ZMod q) = 0 := by
        linear_combination hcast + key
      exact (mul_eq_zero.mp this).resolve_left h9
    have hdvd := (ZMod.natCast_eq_zero_iff _ q).mp hN0
    have hNq := (Nat.prime_dvd_prime_iff_eq hq (hprime i hik)).mp hdvd
    have hlow := N_ge a b k i hik hk ha hb
    have := lt_pow k hk
    omega



def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, _, acc, 0 => acc
  | b, e, acc, f + 1 => pw m (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) f

theorem pw_spec (m : ℕ) : ∀ (f b e acc : ℕ), e < 2 ^ f → pw m b e acc f % m = acc * b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pw]
  | succ f ih =>
    intro b e acc he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [pw, ih _ _ _ he2]
    have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, sq]
    rw [hsplit]
    have h1 : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq (b * b) m).pow _
    have h2 : (if e % 2 = 1 then acc * b % m else acc) ≡ acc * b ^ (e % 2) [MOD m] := by
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [if_neg (by omega), h]; simp [Nat.ModEq]
      · rw [if_pos h, h, pow_one]; exact Nat.mod_modEq _ _
    have h3 := h2.mul h1
    unfold Nat.ModEq at h3
    rw [h3]
    ring_nf

def td (r : ℕ) : ℕ → ℕ → Bool
  | d, 0 => decide (r < d * d)
  | d, f + 1 => decide (r < d * d) || (r % d != 0 && td r (d + 1) f)

theorem td_spec (r : ℕ) : ∀ (f d : ℕ), td r d f = true → ∀ m, d ≤ m → m * m ≤ r → r % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d h m hm hmm
    simp only [td, decide_eq_true_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d h m hm hmm
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rcases Nat.eq_or_lt_of_le hm with h | h
      · subst h; exact h1
      · exact ih (d + 1) h2 m h hmm

theorem prime_of_td (r f : ℕ) (h2 : 2 ≤ r) (h : td r 2 f = true) : r.Prime := by
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hle hdvd => td_spec r f 2 h m hm (Nat.le_sqrt.mp hle) (Nat.mod_eq_zero_of_dvd hdvd)⟩

theorem zpow_iff (q e F : ℕ) (hq : 2 ≤ q) (hF : e < 2 ^ F) :
    (10 : ZMod q) ^ e = 1 ↔ pw q 10 e 1 F % q = 1 := by
  rw [pw_spec q F 10 e 1 hF, one_mul]
  have key : (10 : ZMod q) ^ e = ((10 ^ e : ℕ) : ZMod q) := by simp
  have k1 : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by simp
  rw [key, k1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < q by omega)]

theorem prime_dvd_two_mul_prod {f : ℕ} (hf : f.Prime) :
    ∀ (rs : List ℕ), (∀ r ∈ rs, r.Prime) → f ∣ 2 * rs.prod → f = 2 ∨ f ∈ rs
  | [], _, h => by
    left
    simp only [List.prod_nil, mul_one] at h
    exact (Nat.prime_dvd_prime_iff_eq hf Nat.prime_two).mp h
  | r :: rs, hrs, h => by
    rw [List.prod_cons, mul_left_comm] at h
    rcases hf.dvd_mul.mp h with h1 | h1
    · right
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hf (hrs r (by simp))).mp h1))
    · rcases prime_dvd_two_mul_prod hf rs (fun x hx => hrs x (List.mem_cons_of_mem r hx)) h1 with h2 | h2
      · left; exact h2
      · right; exact List.mem_cons_of_mem r h2

theorem cert2 (q F : ℕ) (rs : List ℕ) (h11 : 11 ≤ q)
    (hc : q - 1 = 2 * rs.prod ∧ q - 1 < 2 ^ F ∧ pw q 10 (q - 1) 1 F % q = 1 ∧
      pw q 10 ((q - 1) / 2) 1 F % q ≠ 1 ∧
      ∀ r ∈ rs, 2 ≤ r ∧ td r 2 400 = true ∧ pw q 10 ((q - 1) / r) 1 F % q ≠ 1) :
    q.Prime ∧ IsPrimitiveRoot (10 : ZMod q) (q - 1) := by
  obtain ⟨hprod, hF, h1, hH, hr⟩ := hc
  have hq2 : 2 ≤ q := by omega
  have hrs : ∀ r ∈ rs, r.Prime := fun r hr' => prime_of_td r 400 (hr r hr').1 (hr r hr').2.1
  have h1' : (10 : ZMod q) ^ (q - 1) = 1 := (zpow_iff q _ F hq2 hF).mpr h1
  have key : ∀ f : ℕ, f.Prime → f ∣ q - 1 → (10 : ZMod q) ^ ((q - 1) / f) ≠ 1 := by
    intro f hf hdvd
    have hfe : (q - 1) / f < 2 ^ F := lt_of_le_of_lt (Nat.div_le_self _ _) hF
    rw [Ne, zpow_iff q _ F hq2 hfe]
    rw [hprod] at hdvd
    rcases prime_dvd_two_mul_prod hf rs hrs hdvd with h | h
    · subst h; exact hH
    · exact (hr f h).2.2
  have hq : q.Prime := lucas_primality q 10 h1' key
  have := Fact.mk hq
  refine ⟨hq, ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  exact orderOf_eq_of_pow_and_pow_div_prime (by omega) h1' key

theorem c17 : Nat.Prime 17 ∧ IsPrimitiveRoot (10 : ZMod 17) (17 - 1) :=
  cert2 17 6 [2, 2, 2] (by norm_num) (by decide +kernel)

theorem c19 : Nat.Prime 19 ∧ IsPrimitiveRoot (10 : ZMod 19) (19 - 1) :=
  cert2 19 6 [3, 3] (by norm_num) (by decide +kernel)

theorem c23 : Nat.Prime 23 ∧ IsPrimitiveRoot (10 : ZMod 23) (23 - 1) :=
  cert2 23 6 [11] (by norm_num) (by decide +kernel)

theorem c29 : Nat.Prime 29 ∧ IsPrimitiveRoot (10 : ZMod 29) (29 - 1) :=
  cert2 29 6 [2, 7] (by norm_num) (by decide +kernel)

theorem c47 : Nat.Prime 47 ∧ IsPrimitiveRoot (10 : ZMod 47) (47 - 1) :=
  cert2 47 7 [23] (by norm_num) (by decide +kernel)

theorem c59 : Nat.Prime 59 ∧ IsPrimitiveRoot (10 : ZMod 59) (59 - 1) :=
  cert2 59 7 [29] (by norm_num) (by decide +kernel)

theorem c61 : Nat.Prime 61 ∧ IsPrimitiveRoot (10 : ZMod 61) (61 - 1) :=
  cert2 61 7 [2, 3, 5] (by norm_num) (by decide +kernel)

theorem c97 : Nat.Prime 97 ∧ IsPrimitiveRoot (10 : ZMod 97) (97 - 1) :=
  cert2 97 8 [2, 2, 2, 2, 3] (by norm_num) (by decide +kernel)

theorem c109 : Nat.Prime 109 ∧ IsPrimitiveRoot (10 : ZMod 109) (109 - 1) :=
  cert2 109 8 [2, 3, 3, 3] (by norm_num) (by decide +kernel)

theorem c113 : Nat.Prime 113 ∧ IsPrimitiveRoot (10 : ZMod 113) (113 - 1) :=
  cert2 113 8 [2, 2, 2, 7] (by norm_num) (by decide +kernel)

theorem c131 : Nat.Prime 131 ∧ IsPrimitiveRoot (10 : ZMod 131) (131 - 1) :=
  cert2 131 9 [5, 13] (by norm_num) (by decide +kernel)

theorem cq1 : Nat.Prime 2870508167 ∧ IsPrimitiveRoot (10 : ZMod 2870508167) (2870508167 - 1) :=
  cert2 2870508167 33 [34211, 41953] (by norm_num) (by decide +kernel)

theorem cq2 : Nat.Prime 4124962896471463703 ∧ IsPrimitiveRoot (10 : ZMod 4124962896471463703) (4124962896471463703 - 1) :=
  cert2 4124962896471463703 63 [34381, 38561, 42379, 36709] (by norm_num) (by decide +kernel)

theorem cq3 : Nat.Prime 8525329638051252947640467120201134739 ∧ IsPrimitiveRoot (10 : ZMod 8525329638051252947640467120201134739) (8525329638051252947640467120201134739 - 1) :=
  cert2 8525329638051252947640467120201134739 124 [40823, 41011, 38167, 37997, 36017, 39733, 35089, 34963] (by norm_num) (by decide +kernel)

theorem cq4 : Nat.Prime 19969156294158170730194236027120734863 ∧ IsPrimitiveRoot (10 : ZMod 19969156294158170730194236027120734863) (19969156294158170730194236027120734863 - 1) :=
  cert2 19969156294158170730194236027120734863 125 [47933, 46181, 46747, 42443, 34301, 41957, 38201, 41351] (by norm_num) (by decide +kernel)

theorem cq5 : Nat.Prime 19909600860950928987175476348913365023 ∧ IsPrimitiveRoot (10 : ZMod 19909600860950928987175476348913365023) (19909600860950928987175476348913365023 - 1) :=
  cert2 19909600860950928987175476348913365023 125 [45757, 43223, 45697, 44053, 36061, 37507, 41357, 44699] (by norm_num) (by decide +kernel)

theorem cq6 : Nat.Prime 19950955735582057237480391356278721703 ∧ IsPrimitiveRoot (10 : ZMod 19950955735582057237480391356278721703) (19950955735582057237480391356278721703 - 1) :=
  cert2 19950955735582057237480391356278721703 125 [43291, 40847, 45281, 36739, 47237, 39367, 39511, 46153] (by norm_num) (by decide +kernel)

theorem cq7 : Nat.Prime 19927858811035622994519269393453418863 ∧ IsPrimitiveRoot (10 : ZMod 19927858811035622994519269393453418863) (19927858811035622994519269393453418863 - 1) :=
  cert2 19927858811035622994519269393453418863 125 [41927, 47407, 45377, 39971, 39983, 43991, 43633, 36013] (by norm_num) (by decide +kernel)

theorem cq8 : Nat.Prime 19939722197407325394434316456289635743 ∧ IsPrimitiveRoot (10 : ZMod 19939722197407325394434316456289635743) (19939722197407325394434316456289635743 - 1) :=
  cert2 19939722197407325394434316456289635743 125 [39443, 44371, 47911, 43411, 41809, 45439, 40529, 35573] (by norm_num) (by decide +kernel)

theorem cq9 : Nat.Prime 19872760639582210214708927941826421623 ∧ IsPrimitiveRoot (10 : ZMod 19872760639582210214708927941826421623) (19872760639582210214708927941826421623 - 1) :=
  cert2 19872760639582210214708927941826421623 125 [38377, 40927, 46811, 46309, 41621, 41549, 45869, 36791] (by norm_num) (by decide +kernel)

theorem cq10 : Nat.Prime 19983529574673133124815118742586427543 ∧ IsPrimitiveRoot (10 : ZMod 19983529574673133124815118742586427543) (19983529574673133124815118742586427543 - 1) :=
  cert2 19983529574673133124815118742586427543 125 [46073, 42073, 39139, 40087, 41057, 46457, 36241, 47527] (by norm_num) (by decide +kernel)

theorem cq11 : Nat.Prime 19901118028229411821771011592141899047 ∧ IsPrimitiveRoot (10 : ZMod 19901118028229411821771011592141899047) (19901118028229411821771011592141899047 - 1) :=
  cert2 19901118028229411821771011592141899047 125 [47807, 44221, 36749, 41231, 39719, 45893, 38861, 43853] (by norm_num) (by decide +kernel)

theorem cq12 : Nat.Prime 19888693692910526730705754862375427407 ∧ IsPrimitiveRoot (10 : ZMod 19888693692910526730705754862375427407) (19888693692910526730705754862375427407 - 1) :=
  cert2 19888693692910526730705754862375427407 125 [44893, 41341, 37159, 39233, 41969, 40177, 52981, 41141] (by norm_num) (by decide +kernel)

theorem cq13 : Nat.Prime 19837262395258884133641618689275771487 ∧ IsPrimitiveRoot (10 : ZMod 19837262395258884133641618689275771487) (19837262395258884133641618689275771487 - 1) :=
  cert2 19837262395258884133641618689275771487 125 [45751, 42787, 42437, 45119, 38671, 36137, 44111, 42929] (by norm_num) (by decide +kernel)

theorem cq14 : Nat.Prime 19942564235128203270510664735373673023 ∧ IsPrimitiveRoot (10 : ZMod 19942564235128203270510664735373673023) (19942564235128203270510664735373673023 - 1) :=
  cert2 19942564235128203270510664735373673023 125 [39199, 40099, 42227, 45763, 46171, 38011, 43013, 43487] (by norm_num) (by decide +kernel)

theorem cq15 : Nat.Prime 19976552560536461760040284035068064327 ∧ IsPrimitiveRoot (10 : ZMod 19976552560536461760040284035068064327) (19976552560536461760040284035068064327 - 1) :=
  cert2 19976552560536461760040284035068064327 125 [48397, 47387, 43691, 41911, 36109, 43283, 39887, 38153] (by norm_num) (by decide +kernel)

theorem cq16 : Nat.Prime 19991180360087480050891123535227723139 ∧ IsPrimitiveRoot (10 : ZMod 19991180360087480050891123535227723139) (19991180360087480050891123535227723139 - 1) :=
  cert2 19991180360087480050891123535227723139 125 [36833, 39847, 43427, 43649, 46877, 46399, 39631, 41681] (by norm_num) (by decide +kernel)

theorem small_1_3 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (3 :: List.replicate k 1) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 4) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 5) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 7) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 8) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 9) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 10) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 7) (k := 11) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 13) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 14) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 15) (by norm_num) 1 3))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_1_7 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (7 :: List.replicate k 1) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 3) (k := 3) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 4) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 5) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 7) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 8) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 9) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 10) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 11) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 13) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 14) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 15) (by norm_num) 1 7))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_1_9 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (9 :: List.replicate k 1) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 4) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 5) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 7) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 8) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 9) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 10) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 11) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 13) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 14) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 15) (by norm_num) 1 9))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_3_1 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (1 :: List.replicate k 3) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 2) (k := 3) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 4) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 5) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 6) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 7) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 8) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 9) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 10) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 10) (k := 11) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 12) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 13) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 14) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 15) (by norm_num) 3 1))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_3_7 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (7 :: List.replicate k 3) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 4) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 5) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 7) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 8) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 9) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 10) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 8) (k := 11) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 13) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 14) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 15) (by norm_num) 3 7))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_3_9 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (9 :: List.replicate k 3) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 4) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 5) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 7) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 8) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 9) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 10) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 11) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 13) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 14) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 15) (by norm_num) 3 9))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_7_1 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (1 :: List.replicate k 7) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 4) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 5) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 6) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 7) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 8) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 9) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 10) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 11) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 12) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 7) (k := 13) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 14) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 15) (by norm_num) 7 1))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_7_3 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (3 :: List.replicate k 7) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 4) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 5) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 7) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 8) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 9) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 10) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 8) (k := 11) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 13) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 14) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 15) (by norm_num) 7 3))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_7_9 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (9 :: List.replicate k 7) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 4) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 5) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 7) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 6) (k := 8) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 9) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 10) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 11) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 10) (k := 13) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 14) (k := 14) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 15) (by norm_num) 7 9))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_9_1 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (1 :: List.replicate k 9) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 1) (k := 3) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 4) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 5) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 6) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 7) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 8) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 9) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 10) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 11) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 12) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 13) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 14) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 1) (k := 15) (by norm_num) 9 1))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_9_3 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (3 :: List.replicate k 9) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 4) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 5) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 7) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 8) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 9) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 10) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 11) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 13) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 14) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 15) (by norm_num) 9 3))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small_9_7 (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15)
    (h : ∀ l : List ℕ, l.Perm (7 :: List.replicate k 9) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  interval_cases k
  · exact absurd (h _ (pos_perm (j := 0) (k := 3) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 4) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 5) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 6) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 7) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 8) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 9) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 2) (k := 10) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 11) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 0) (k := 12) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 4) (k := 13) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 3) (k := 14) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])
  · exact absurd (h _ (pos_perm (j := 5) (k := 15) (by norm_num) 9 7))
      (by norm_num [List.replicate, Nat.ofDigits])

theorem small (k a b : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 15) (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hab : a ≠ b)
    (h : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  all_goals first
    | exact absurd rfl hab
    | exact small_1_3 k hk3 hk h
    | exact small_1_7 k hk3 hk h
    | exact small_1_9 k hk3 hk h
    | exact small_3_1 k hk3 hk h
    | exact small_3_7 k hk3 hk h
    | exact small_3_9 k hk3 hk h
    | exact small_7_1 k hk3 hk h
    | exact small_7_3 k hk3 hk h
    | exact small_7_9 k hk3 hk h
    | exact small_9_1 k hk3 hk h
    | exact small_9_3 k hk3 hk h
    | exact small_9_7 k hk3 hk h

set_option maxHeartbeats 4000000 in
theorem big (n : ℕ)
    (hS : ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ n → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ n)
    (hn : 17 ≤ n) : 10^525 < n := by
  have hpos : 0 < n := by omega
  have d17 : 16 ∣ n := hS 17 c17.1 (by norm_num) (by omega) c17.2
  have n32 : 32 ≤ n := by omega
  have d19 : 18 ∣ n := hS 19 c19.1 (by norm_num) (by omega) c19.2
  have n144 : 144 ≤ n := by
    have h := Nat.le_of_dvd hpos (Nat.lcm_dvd d17 d19)
    have e : Nat.lcm 16 18 = 144 := by decide +kernel
    rw [e] at h
    exact h
  have d23 : 22 ∣ n := hS 23 c23.1 (by norm_num) (le_trans (by norm_num) n144) c23.2
  have d29 : 28 ∣ n := hS 29 c29.1 (by norm_num) (le_trans (by norm_num) n144) c29.2
  have d47 : 46 ∣ n := hS 47 c47.1 (by norm_num) (le_trans (by norm_num) n144) c47.2
  have d59 : 58 ∣ n := hS 59 c59.1 (by norm_num) (le_trans (by norm_num) n144) c59.2
  have d61 : 60 ∣ n := hS 61 c61.1 (by norm_num) (le_trans (by norm_num) n144) c61.2
  have d97 : 96 ∣ n := hS 97 c97.1 (by norm_num) (le_trans (by norm_num) n144) c97.2
  have d109 : 108 ∣ n := hS 109 c109.1 (by norm_num) (le_trans (by norm_num) n144) c109.2
  have d113 : 112 ∣ n := hS 113 c113.1 (by norm_num) (le_trans (by norm_num) n144) c113.2
  have d131 : 130 ∣ n := hS 131 c131.1 (by norm_num) (le_trans (by norm_num) n144) c131.2
  have hM0 : 2884321440 ∣ n := by
    have h := (Nat.lcm_dvd d17 (Nat.lcm_dvd d19 (Nat.lcm_dvd d23 (Nat.lcm_dvd d29 (Nat.lcm_dvd d47 (Nat.lcm_dvd d59 (Nat.lcm_dvd d61 (Nat.lcm_dvd d97 (Nat.lcm_dvd d109 (Nat.lcm_dvd d113 d131))))))))))
    have e : (Nat.lcm 16 (Nat.lcm 18 (Nat.lcm 22 (Nat.lcm 28 (Nat.lcm 46 (Nat.lcm 58 (Nat.lcm 60 (Nat.lcm 96 (Nat.lcm 108 (Nat.lcm 112 130)))))))))) = 2884321440 := by decide +kernel
    rw [e] at h
    exact h
  have hq1 : 2870508166 ∣ n := hS 2870508167 cq1.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM0)) cq1.2
  have hM1 : 4139734123444439520 ∣ n := by
    have h := Nat.lcm_dvd hq1 hM0
    have e : Nat.lcm 2870508166 2884321440 = 4139734123444439520 := by decide +kernel
    rw [e] at h
    exact h
  have hq2 : 4124962896471463702 ∣ n := hS 4124962896471463703 cq2.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM1)) cq2.2
  have hM2 : 8538124830232565556325445183707151520 ∣ n := by
    have h := Nat.lcm_dvd hq2 hM1
    have e : Nat.lcm 4124962896471463702 4139734123444439520 = 8538124830232565556325445183707151520 := by decide +kernel
    rw [e] at h
    exact h
  have hq3 : 8525329638051252947640467120201134738 ∣ n := hS 8525329638051252947640467120201134739 cq3.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM2)) cq3.2
  have hM3 : 36395164334281506817495479050136080407787887436070831178588161094850750880 ∣ n := by
    have h := Nat.lcm_dvd hq3 hM2
    have e : Nat.lcm 8525329638051252947640467120201134738 8538124830232565556325445183707151520 = 36395164334281506817495479050136080407787887436070831178588161094850750880 := by decide +kernel
    rw [e] at h
    exact h
  have hq4 : 19969156294158170730194236027120734862 ∣ n := hS 19969156294158170730194236027120734863 cq4.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM3)) cq4.2
  have hM4 : 363390362471419260775343138438045196625948922492169205408569848361954820894645209366304830696759264039046589280 ∣ n := by
    have h := Nat.lcm_dvd hq4 hM3
    have e : Nat.lcm 19969156294158170730194236027120734862 36395164334281506817495479050136080407787887436070831178588161094850750880 = 363390362471419260775343138438045196625948922492169205408569848361954820894645209366304830696759264039046589280 := by decide +kernel
    rw [e] at h
    exact h
  have hq5 : 19909600860950928987175476348913365022 ∣ n := hS 19909600860950928987175476348913365023 cq5.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM4)) cq5.2
  have hM5 : 3617478536761119534543805981989689270673082768261578200053538258927863307256422821493282323789347885078591542962573055613313442388218973158376082080 ∣ n := by
    have h := Nat.lcm_dvd hq5 hM4
    have e : Nat.lcm 19909600860950928987175476348913365022 363390362471419260775343138438045196625948922492169205408569848361954820894645209366304830696759264039046589280 = 3617478536761119534543805981989689270673082768261578200053538258927863307256422821493282323789347885078591542962573055613313442388218973158376082080 := by decide +kernel
    rw [e] at h
    exact h
  have hq6 : 19950955735582057237480391356278721702 ∣ n := hS 19950955735582057237480391356278721703 cq6.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM5)) cq6.2
  have hM6 : 36086077080669622833239531075495815733468107433068482530245501369049959380624717939460445897383694799156488514733265017657495361410945073856918657765068021002386619367886698816714650080 ∣ n := by
    have h := Nat.lcm_dvd hq6 hM5
    have e : Nat.lcm 19950955735582057237480391356278721702 3617478536761119534543805981989689270673082768261578200053538258927863307256422821493282323789347885078591542962573055613313442388218973158376082080 = 36086077080669622833239531075495815733468107433068482530245501369049959380624717939460445897383694799156488514733265017657495361410945073856918657765068021002386619367886698816714650080 := by decide +kernel
    rw [e] at h
    exact h
  have hq7 : 19927858811035622994519269393453418862 ∣ n := hS 19927858811035622994519269393453418863 cq7.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM6)) cq7.2
  have hM7 : 359559124553866397641742899932145493830003393698330412855327362596178949846339192358400443305600641963637124968750346575802465952827510849052390655712543712575024033160677855245908991080058148992327760221830252329000904480 ∣ n := by
    have h := Nat.lcm_dvd hq7 hM6
    have e : Nat.lcm 19927858811035622994519269393453418862 36086077080669622833239531075495815733468107433068482530245501369049959380624717939460445897383694799156488514733265017657495361410945073856918657765068021002386619367886698816714650080 = 359559124553866397641742899932145493830003393698330412855327362596178949846339192358400443305600641963637124968750346575802465952827510849052390655712543712575024033160677855245908991080058148992327760221830252329000904480 := by decide +kernel
    rw [e] at h
    exact h
  have hq8 : 19939722197407325394434316456289635742 ∣ n := hS 19939722197407325394434316456289635743 cq8.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM7)) cq8.2
  have hM8 : 3584754528573537546730425252494886951735743498731542441381375182197708444714172730415817464868931771930770645907434540334406588865413950141080158728094373215191971665492102010555841392336149612676643965803638422440198302110232472883918836852952763983867962080 ∣ n := by
    have h := Nat.lcm_dvd hq8 hM7
    have e : Nat.lcm 19939722197407325394434316456289635742 359559124553866397641742899932145493830003393698330412855327362596178949846339192358400443305600641963637124968750346575802465952827510849052390655712543712575024033160677855245908991080058148992327760221830252329000904480 = 3584754528573537546730425252494886951735743498731542441381375182197708444714172730415817464868931771930770645907434540334406588865413950141080158728094373215191971665492102010555841392336149612676643965803638422440198302110232472883918836852952763983867962080 := by decide +kernel
    rw [e] at h
    exact h
  have hq9 : 19872760639582210214708927941826421622 ∣ n := hS 19872760639582210214708927941826421623 cq9.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM8)) cq9.2
  have hM9 : 35619484349000139239706309580612782070920104099510341052162864298918392074437812008496709197178168275632219838636432490641306142729349851321935488804472963138157918502343610870207891867070148925438465269858176465200975997524270223403092776615385421526088019553292886740026877697085910167994046880 ∣ n := by
    have h := Nat.lcm_dvd hq9 hM8
    have e : Nat.lcm 19872760639582210214708927941826421622 3584754528573537546730425252494886951735743498731542441381375182197708444714172730415817464868931771930770645907434540334406588865413950141080158728094373215191971665492102010555841392336149612676643965803638422440198302110232472883918836852952763983867962080 = 35619484349000139239706309580612782070920104099510341052162864298918392074437812008496709197178168275632219838636432490641306142729349851321935488804472963138157918502343610870207891867070148925438465269858176465200975997524270223403092776615385421526088019553292886740026877697085910167994046880 := by decide +kernel
    rw [e] at h
    exact h
  have hq10 : 19983529574673133124815118742586427542 ∣ n := hS 19983529574673133124815118742586427543 cq10.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM9)) cq10.2
  have hM10 : 355901509461425537315467295937783744838071871410131768500824916402232779187132077903511063233682306546632149564289586244954384039669232011047432980393870294948954710166417792244965245932914598632723040384943571724691707423125361416194871575611533547828764250982158851091020412080309476734193191830931252886816940069482090471235584480 ∣ n := by
    have h := Nat.lcm_dvd hq10 hM9
    have e : Nat.lcm 19983529574673133124815118742586427542 35619484349000139239706309580612782070920104099510341052162864298918392074437812008496709197178168275632219838636432490641306142729349851321935488804472963138157918502343610870207891867070148925438465269858176465200975997524270223403092776615385421526088019553292886740026877697085910167994046880 = 355901509461425537315467295937783744838071871410131768500824916402232779187132077903511063233682306546632149564289586244954384039669232011047432980393870294948954710166417792244965245932914598632723040384943571724691707423125361416194871575611533547828764250982158851091020412080309476734193191830931252886816940069482090471235584480 := by decide +kernel
    rw [e] at h
    exact h
  have hq11 : 19901118028229411821771011592141899046 ∣ n := hS 19901118028229411821771011592141899047 cq11.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM10)) cq11.2
  have hM11 : 3541418973108418172452515738829421452683463518048700263256730104039483574100857608157493824031401507942562742721269447898433308520640017206145103982131310759955834035748766865674485797878500605795494262926992227244616206659899564662926740594694145120486195615552001850874724518941916809343732189047681987554217978102805347023272360741850977978885099314464656019482203040 ∣ n := by
    have h := Nat.lcm_dvd hq11 hM10
    have e : Nat.lcm 19901118028229411821771011592141899046 355901509461425537315467295937783744838071871410131768500824916402232779187132077903511063233682306546632149564289586244954384039669232011047432980393870294948954710166417792244965245932914598632723040384943571724691707423125361416194871575611533547828764250982158851091020412080309476734193191830931252886816940069482090471235584480 = 3541418973108418172452515738829421452683463518048700263256730104039483574100857608157493824031401507942562742721269447898433308520640017206145103982131310759955834035748766865674485797878500605795494262926992227244616206659899564662926740594694145120486195615552001850874724518941916809343732189047681987554217978102805347023272360741850977978885099314464656019482203040 := by decide +kernel
    rw [e] at h
    exact h
  have hq12 : 19888693692910526730705754862375427406 ∣ n := hS 19888693692910526730705754862375427407 cq12.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM11)) cq12.2
  have hM12 : 35217098597207535389099128769201529131457879562644265928838703462767034851265873499710272198043014166329089417034903832660723387393982282849737822551351403219243732967327479952997678967664771125719358778138936968890592295561616129426399577547800849097410725062629461462325494118939671957554778357764365845042876508669960138396936310145142076018656818777229602834506353067808711913898117403013834715236257120 ∣ n := by
    have h := Nat.lcm_dvd hq12 hM11
    have e : Nat.lcm 19888693692910526730705754862375427406 3541418973108418172452515738829421452683463518048700263256730104039483574100857608157493824031401507942562742721269447898433308520640017206145103982131310759955834035748766865674485797878500605795494262926992227244616206659899564662926740594694145120486195615552001850874724518941916809343732189047681987554217978102805347023272360741850977978885099314464656019482203040 = 35217098597207535389099128769201529131457879562644265928838703462767034851265873499710272198043014166329089417034903832660723387393982282849737822551351403219243732967327479952997678967664771125719358778138936968890592295561616129426399577547800849097410725062629461462325494118939671957554778357764365845042876508669960138396936310145142076018656818777229602834506353067808711913898117403013834715236257120 := by decide +kernel
    rw [e] at h
    exact h
  have hq13 : 19837262395258884133641618689275771486 ∣ n := hS 19837262395258884133641618689275771487 cq13.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM12)) cq13.2
  have hM13 : 349305412836254720922258688861426891574235913061270291544617354130335883307750883816947870202419988850714008174970211878508901979296871832042554820515665177083984113815595870496939673887082117823386961757581648270738019254546864497518226287580642204572581530269845399274764105731622565932553906402895704682204528806918992345438868121621285754618092033955044493786665562780963380530403555784088935369218721655158825941180219328290202573530240160 ∣ n := by
    have h := Nat.lcm_dvd hq13 hM12
    have e : Nat.lcm 19837262395258884133641618689275771486 35217098597207535389099128769201529131457879562644265928838703462767034851265873499710272198043014166329089417034903832660723387393982282849737822551351403219243732967327479952997678967664771125719358778138936968890592295561616129426399577547800849097410725062629461462325494118939671957554778357764365845042876508669960138396936310145142076018656818777229602834506353067808711913898117403013834715236257120 = 349305412836254720922258688861426891574235913061270291544617354130335883307750883816947870202419988850714008174970211878508901979296871832042554820515665177083984113815595870496939673887082117823386961757581648270738019254546864497518226287580642204572581530269845399274764105731622565932553906402895704682204528806918992345438868121621285754618092033955044493786665562780963380530403555784088935369218721655158825941180219328290202573530240160 := by decide +kernel
    rw [e] at h
    exact h
  have hq14 : 19942564235128203270510664735373673022 ∣ n := hS 19942564235128203270510664735373673023 cq14.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM13)) cq14.2
  have hM14 : 3483022816582492702573414064945836701670636276655832909135918778073683456929041121579782153335398099201938919776233326360858279774687898888616268244151312860919496920090995016796124705148140029140835042455694654591827837899190877685873850499143552665377641944368376111283188266155609458393916460729509060680204918805482026669947786331660292638485198621289712173522318245749844681745057942559870763367755707794707127943361163584042569026508547627300835467865235697217989824486481760 ∣ n := by
    have h := Nat.lcm_dvd hq14 hM13
    have e : Nat.lcm 19942564235128203270510664735373673022 349305412836254720922258688861426891574235913061270291544617354130335883307750883816947870202419988850714008174970211878508901979296871832042554820515665177083984113815595870496939673887082117823386961757581648270738019254546864497518226287580642204572581530269845399274764105731622565932553906402895704682204528806918992345438868121621285754618092033955044493786665562780963380530403555784088935369218721655158825941180219328290202573530240160 = 3483022816582492702573414064945836701670636276655832909135918778073683456929041121579782153335398099201938919776233326360858279774687898888616268244151312860919496920090995016796124705148140029140835042455694654591827837899190877685873850499143552665377641944368376111283188266155609458393916460729509060680204918805482026669947786331660292638485198621289712173522318245749844681745057942559870763367755707794707127943361163584042569026508547627300835467865235697217989824486481760 := by decide +kernel
    rw [e] at h
    exact h
  have hq15 : 19976552560536461760040284035068064326 ∣ n := hS 19976552560536461760040284035068064327 cq15.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM14)) cq15.2
  have hM15 : 34789394182503956799609282380364763989730562121185559934934931881313618192537727882684469532813901339758954416371012851223881396068213641788967285844404956106670432853180992937525528110786477821720792619319749327048409063352936789378801564853766463232408064770093175975934043142976286485342625456344626991412763985056302142371848856534106001007945021337175714488291266799706610178792004679403014944074694499596275040769530499450204302353969472811620816418492545111669980765175811454247267766229518720362616138552846880 ∣ n := by
    have h := Nat.lcm_dvd hq15 hM14
    have e : Nat.lcm 19976552560536461760040284035068064326 3483022816582492702573414064945836701670636276655832909135918778073683456929041121579782153335398099201938919776233326360858279774687898888616268244151312860919496920090995016796124705148140029140835042455694654591827837899190877685873850499143552665377641944368376111283188266155609458393916460729509060680204918805482026669947786331660292638485198621289712173522318245749844681745057942559870763367755707794707127943361163584042569026508547627300835467865235697217989824486481760 = 34789394182503956799609282380364763989730562121185559934934931881313618192537727882684469532813901339758954416371012851223881396068213641788967285844404956106670432853180992937525528110786477821720792619319749327048409063352936789378801564853766463232408064770093175975934043142976286485342625456344626991412763985056302142371848856534106001007945021337175714488291266799706610178792004679403014944074694499596275040769530499450204302353969472811620816418492545111669980765175811454247267766229518720362616138552846880 := by decide +kernel
    rw [e] at h
    exact h
  have hq16 : 19991180360087480050891123535227723138 ∣ n := hS 19991180360087480050891123535227723139 cq16.1 (by norm_num)
    (le_trans (by norm_num) (Nat.le_of_dvd hpos hM15)) cq16.2
  have hM16 : 347740526860307367384097172397206745328874569907145930390658841400689788769918366037120555932337391457972681374552280214945663920678336794272907543526813187839523792175641566453301915019838477890505374595330512147288767776562337320092752332206769697914511812279197362937264338420586850141684465311151146631923112759340522451891295298135473410569549301123211867182847487120915568201989963128264662671371730379845447862137726061830529119388410881073432723319976917305643060578328845372023501405999136015583201679190751317282467089585363070490008935173554720 ∣ n := by
    have h := Nat.lcm_dvd hq16 hM15
    have e : Nat.lcm 19991180360087480050891123535227723138 34789394182503956799609282380364763989730562121185559934934931881313618192537727882684469532813901339758954416371012851223881396068213641788967285844404956106670432853180992937525528110786477821720792619319749327048409063352936789378801564853766463232408064770093175975934043142976286485342625456344626991412763985056302142371848856534106001007945021337175714488291266799706610178792004679403014944074694499596275040769530499450204302353969472811620816418492545111669980765175811454247267766229518720362616138552846880 = 347740526860307367384097172397206745328874569907145930390658841400689788769918366037120555932337391457972681374552280214945663920678336794272907543526813187839523792175641566453301915019838477890505374595330512147288767776562337320092752332206769697914511812279197362937264338420586850141684465311151146631923112759340522451891295298135473410569549301123211867182847487120915568201989963128264662671371730379845447862137726061830529119388410881073432723319976917305643060578328845372023501405999136015583201679190751317282467089585363070490008935173554720 := by decide +kernel
    rw [e] at h
    exact h
  refine lt_of_lt_of_le ?_ (Nat.le_of_dvd hpos hM16)
  decide +kernel

theorem final : OMA.R_oeis_a003459_R1_H2_R1.H1 := by
  intro k a b hk3 ha hb hab hperm
  have hprime : ∀ j ≤ k,
      (Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a)).Prime :=
    fun j hj => hperm _ (pos_perm hj a b)
  have hS : ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 :=
    fun q hq h11 hle hprim => slinko k a b (by omega) ha hb hab hprime q hq h11 hle hprim
  by_cases hk : k ≤ 15
  · exact (small k a b hk3 hk ha hb hab hperm).elim
  · exact ⟨big (k+1) hS (by omega), hS⟩

end OMA.Proof_oeis_a003459_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a003459_R1_H2_R1.H1 := by
  exact OMA.Proof_oeis_a003459_R1_H2_R1_H1.final

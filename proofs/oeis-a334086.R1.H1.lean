import OMAReductions.R_oeis_a334086_R1

-- Step oeis-a334086.R1.H1: hypothesis H1 of reduction oeis-a334086.R1
-- Credit: @happyc0der
-- H1 := Set.ncard {n : ℕ | 0 < n ∧ n ≤ 4592329 ∧ ¬ Rep n} = 216

namespace A334086H1

theorem foldl_lor_testBit (f : ℕ → ℕ) (n : ℕ) :
    ∀ (l : List ℕ) (a0 : ℕ),
      (l.foldl (fun a i => a ||| f i) a0).testBit n = (a0.testBit n || l.any (fun i => (f i).testBit n)) := by
  intro l
  induction l with
  | nil => intro a0; simp
  | cons i l ih =>
    intro a0
    rw [List.foldl_cons, ih, Nat.testBit_lor, List.any_cons, Bool.or_assoc]

theorem foldl_lor_iff (f : ℕ → ℕ) (n : ℕ) (l : List ℕ) :
    (l.foldl (fun a i => a ||| f i) 0).testBit n = true ↔ ∃ i ∈ l, (f i).testBit n = true := by
  rw [foldl_lor_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]

def tri (y : ℕ) : ℕ := y * (y + 1) / 2

theorem tri_split (t a : ℕ) : ∃ w, tri (64 * t + a) = tri a + 32 * w := by
  refine ⟨64 * t * t + t * (2 * a + 1), ?_⟩
  unfold tri
  have h : (64 * t + a) * (64 * t + a + 1) = a * (a + 1) + 2 * (32 * (64 * t * t + t * (2 * a + 1))) := by
    ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem tri_mod (y : ℕ) : tri y % 32 = tri (y % 64) % 32 := by
  obtain ⟨w, hw⟩ := tri_split (y / 64) (y % 64)
  rw [Nat.div_add_mod] at hw
  omega

def TBa (a : ℕ) : ℕ :=
  (List.range ((3094 - a) / 64)).foldl (fun acc t => acc ||| (1 <<< (tri (64 * t + a) / 32))) 0

theorem TBa_iff (a i : ℕ) :
    (TBa a).testBit i = true ↔ ∃ t < (3094 - a) / 64, tri (64 * t + a) / 32 = i := by
  unfold TBa
  rw [foldl_lor_iff]
  simp only [List.mem_range, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

def TB (k : ℕ) : ℕ :=
  (List.range 64).foldl (fun acc b => acc ||| (if tri b % 32 = k then TBa b else 0)) 0

theorem TB_iff (k : ℕ) (hk : k < 32) (i : ℕ) :
    (TB k).testBit i = true ↔ ∃ z < 3031, tri z = 32 * i + k := by
  unfold TB
  rw [foldl_lor_iff]
  simp only [List.mem_range]
  constructor
  · rintro ⟨b, hb, h⟩
    split_ifs at h with hbk
    · rw [TBa_iff] at h
      obtain ⟨t, ht, hti⟩ := h
      refine ⟨64 * t + b, by omega, ?_⟩
      have hm := tri_mod (64 * t + b)
      have h64 : (64 * t + b) % 64 = b := by omega
      rw [h64] at hm
      omega
    · simp at h
  · rintro ⟨z, hz, hzi⟩
    refine ⟨z % 64, Nat.mod_lt _ (by norm_num), ?_⟩
    have hm := tri_mod z
    rw [if_pos (by omega), TBa_iff]
    refine ⟨z / 64, by omega, ?_⟩
    rw [Nat.div_add_mod]
    omega

def sumC (c : ℕ) : ℕ :=
  (List.range 64).foldl (fun acc a => acc ||| ((List.range ((3094 - a) / 64)).foldl
    (fun acc2 t => acc2 ||| (TB ((c + 32 - tri a % 32) % 32) <<<
      ((tri (64 * t + a) + (c + 32 - tri a % 32) % 32) / 32))) 0)) 0

theorem sumC_iff (c : ℕ) (hc : c < 32) (q : ℕ) :
    (sumC c).testBit q = true ↔ ∃ y < 3031, ∃ z < 3031, 32 * q + c = tri y + tri z := by
  unfold sumC
  rw [foldl_lor_iff]
  simp only [List.mem_range, foldl_lor_iff, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le]
  constructor
  · rintro ⟨a, ha, t, ht, hle, hb⟩
    rw [TB_iff _ (Nat.mod_lt _ (by norm_num))] at hb
    obtain ⟨z, hz, hzq⟩ := hb
    refine ⟨64 * t + a, by omega, z, hz, ?_⟩
    have hm := tri_mod (64 * t + a)
    have h64 : (64 * t + a) % 64 = a := by omega
    rw [h64] at hm
    omega
  · rintro ⟨y, hy, z, hz, he⟩
    refine ⟨y % 64, Nat.mod_lt _ (by norm_num), y / 64, by omega, ?_⟩
    have hm := tri_mod y
    rw [Nat.div_add_mod]
    refine ⟨by omega, ?_⟩
    rw [TB_iff _ (Nat.mod_lt _ (by norm_num))]
    exact ⟨z, hz, by omega⟩

def repC (r : ℕ) : ℕ :=
  (List.range 20).foldl (fun acc u => acc ||| (sumC r <<< (u ^ 4))) 0 |||
  (List.range 19).foldl (fun acc u => acc ||| (sumC ((r + 30) % 32) <<<
      ((2 * (2 * u + 1) ^ 4 + (r + 30) % 32) / 32))) 0

theorem odd4 : ∀ u < 19, (2 * u + 1) ^ 4 % 16 = 1 := by decide

theorem repC_iff (r : ℕ) (hr : r < 32) (q : ℕ) :
    (repC r).testBit q = true ↔
      ∃ x < 39, ∃ y < 3031, ∃ z < 3031, 32 * q + r = 2 * x ^ 4 + tri y + tri z := by
  unfold repC
  rw [Nat.testBit_lor, Bool.or_eq_true, foldl_lor_iff, foldl_lor_iff]
  simp only [List.mem_range, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    sumC_iff r hr, sumC_iff ((r + 30) % 32) (Nat.mod_lt _ (by norm_num))]
  constructor
  · rintro (⟨u, hu, hle, y, hy, z, hz, he⟩ | ⟨u, hu, hle, y, hy, z, hz, he⟩)
    · refine ⟨2 * u, by omega, y, hy, z, hz, ?_⟩
      have h16 : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
      rw [h16]
      omega
    · refine ⟨2 * u + 1, by omega, y, hy, z, hz, ?_⟩
      have := odd4 u hu
      omega
  · rintro ⟨x, hx, y, hy, z, hz, he⟩
    rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
    · left
      have h16 : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
      rw [h16] at he
      exact ⟨u, by omega, by omega, y, hy, z, hz, by omega⟩
    · right
      have := odd4 u (by omega)
      exact ⟨u, by omega, by omega, y, hy, z, hz, by omega⟩

theorem rep_iff (n : ℕ) (hn : n ≤ 4592329) :
    OMA.S_oeis_a334086.Rep n ↔ ∃ x < 39, ∃ y < 3031, ∃ z < 3031, n = 2 * x ^ 4 + tri y + tri z := by
  unfold OMA.S_oeis_a334086.Rep tri
  constructor
  · rintro ⟨x, y, z, h⟩
    have hx : x < 39 := by
      by_contra hx
      have : 39 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left (Nat.le_of_not_lt hx) 4
      omega
    have hy : y < 3031 := by
      by_contra hy
      have : 3031 * 3032 ≤ y * (y + 1) := Nat.mul_le_mul (Nat.le_of_not_lt hy) (by omega)
      omega
    have hz : z < 3031 := by
      by_contra hz
      have : 3031 * 3032 ≤ z * (z + 1) := Nat.mul_le_mul (Nat.le_of_not_lt hz) (by omega)
      omega
    exact ⟨x, hx, y, hy, z, hz, h⟩
  · rintro ⟨x, -, y, -, z, -, h⟩
    exact ⟨x, y, z, h⟩

def exL : List ℕ := [19, 82, 109, 118, 145, 149, 271, 280, 296, 349, 350, 371, 392, 454, 491, 643, 670, 692, 754, 755, 923, 937, 986, 989, 1021, 1031, 1150, 1189, 1210, 1294, 1346, 1372, 1610, 1682, 1699, 1720, 1819, 1913, 2050, 2065, 2141, 2227, 2479, 2524, 2753, 2996, 3184, 3451, 3590, 3805, 3968, 4129, 4139, 4199, 4261, 4706, 5185, 5327, 6124, 6286, 6637, 6664, 7117, 7294, 7510, 7604, 7615, 7699, 7784, 7861, 8023, 8182, 8330, 8644, 9019, 9058, 9310, 9655, 9826, 10036, 10135, 10255, 10810, 10871, 10897, 10960, 11017, 11200, 11395, 11401, 11602, 11830, 12094, 13039, 13309, 13909, 14072, 15953, 16100, 16405, 17164, 17339, 18433, 18725, 22696, 22777, 23368, 23896, 24535, 25387, 25429, 25846, 25930, 26110, 26221, 27208, 28237, 28714, 31100, 31219, 31516, 33040, 33202, 34264, 34669, 35587, 35989, 36622, 37093, 37099, 37657, 37750, 37912, 38089, 38761, 39487, 43612, 44540, 44648, 51652, 53857, 55162, 55516, 58043, 65317, 66337, 68371, 70294, 74821, 75115, 78910, 79690, 80563, 81473, 86479, 87541, 89077, 90097, 91195, 93562, 96187, 98182, 104345, 107212, 110494, 113314, 114911, 119842, 126559, 135655, 143612, 146869, 155119, 155833, 163690, 165172, 173299, 199537, 203590, 208234, 234527, 234799, 235426, 250651, 253393, 259258, 264679, 275467, 277027, 284914, 285565, 364924, 375874, 381040, 386581, 458842, 478771, 490189, 492022, 508018, 531739, 577345, 592531, 645259, 661099, 740131, 825439, 902965, 1149925, 1268722, 1444732, 2300473, 3064159, 3177019, 3372266, 4592329]

def exC (r : ℕ) : ℕ := (exL.filter (fun e => e % 32 = r)).foldl (fun acc e => acc ||| (1 <<< (e / 32))) 0

theorem exC_iff (r : ℕ) (hr : r < 32) (q : ℕ) : (exC r).testBit q = true ↔ 32 * q + r ∈ exL := by
  unfold exC
  rw [foldl_lor_iff]
  simp only [List.mem_filter, decide_eq_true_eq, Nat.one_shiftLeft, Nat.testBit_two_pow]
  constructor
  · rintro ⟨e, ⟨he, her⟩, heq⟩
    have h32 : 32 * q + r = e := by omega
    rw [h32]
    exact he
  · intro h
    exact ⟨32 * q + r, ⟨h, by omega⟩, by omega⟩

def maskC (r : ℕ) : ℕ := (1 <<< ((4592329 - r) / 32 + 1)) - 1

theorem maskC_testBit (r q : ℕ) (h : 32 * q + r ≤ 4592329) : (maskC r).testBit q = true := by
  unfold maskC
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

def check (r : ℕ) : Bool :=
  ((((repC r ||| exC r) &&& maskC r) == maskC r) && ((repC r &&& exC r) == 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_all : ∀ r : ℕ, r < 32 → check r = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | n + 32, h => absurd h (by omega)

theorem exL_bounds : ∀ e ∈ exL, 0 < e ∧ e ≤ 4592329 := by
  decide +kernel

theorem exL_nodup : exL.Nodup := by
  decide +kernel

theorem exL_length : exL.length = 216 := by
  decide +kernel

theorem key (n : ℕ) (hn : n ≤ 4592329) : OMA.S_oeis_a334086.Rep n ↔ n ∉ exL := by
  have hr : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hc := check_all (n % 32) hr
  unfold check at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  have hq : 32 * (n / 32) + n % 32 = n := Nat.div_add_mod n 32
  have hm := maskC_testBit (n % 32) (n / 32) (by omega)
  have b1 := congrArg (fun m => Nat.testBit m (n / 32)) h1
  have b2 := congrArg (fun m => Nat.testBit m (n / 32)) h2
  simp only [Nat.testBit_land, Nat.testBit_lor, hm, Bool.and_true, Nat.zero_testBit] at b1 b2
  have hrep := repC_iff (n % 32) hr (n / 32)
  have hex := exC_iff (n % 32) hr (n / 32)
  rw [hq] at hrep hex
  rw [rep_iff n hn, ← hrep, ← hex]
  revert b1 b2
  cases (repC (n % 32)).testBit (n / 32) <;> cases (exC (n % 32)).testBit (n / 32) <;> simp

theorem set_eq :
    {n : ℕ | 0 < n ∧ n ≤ 4592329 ∧ ¬ OMA.S_oeis_a334086.Rep n} = ↑exL.toFinset := by
  ext n
  simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨hn0, hnN, hnr⟩
    by_contra h
    exact hnr ((key n hnN).2 h)
  · intro hn
    have hb := exL_bounds n hn
    exact ⟨hb.1, hb.2, fun hr => (key n hb.2).1 hr hn⟩

end A334086H1

theorem OMA.solution : OMA.R_oeis_a334086_R1.H1 := by
  unfold OMA.R_oeis_a334086_R1.H1
  rw [A334086H1.set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup A334086H1.exL_nodup,
    A334086H1.exL_length]

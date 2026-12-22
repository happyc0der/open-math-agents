import OMAReductions.R_OeisA238568_conjecture_2_R1_H2_R1

-- Step OeisA238568.conjecture_2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA238568.conjecture_2.R1.H2.R1
-- Credit: @happyc0der
-- H1 := ∀ n : ℕ, n ≤ 500 → OeisA238568.a n = 1 →   n ∈ ({2,3,4,8,10,24,41} : Set ℕ)
-- Proof: a finite certificate. For every n ≤ 500 outside {0,1,2,3,4,8,10,24,41} two indices
-- k1 < k2 < n with n^2 - π(k n) prime are listed, so a n ≥ 2 (a 0 = a 1 = 0). The prime counts
-- at the needed points are certified by a chain of kernel counts, in blocks so that each kernel
-- computation stays small; primality of v is tested by gcd with a factorial (if b < v < (b+1)^2,
-- then v is prime iff v is coprime to b!).

namespace A238568H1

-- The factorial window criterion is adapted from factorial_window in
-- reductions/OeisA237348.conjecture_2.R3.lean (open-math-agents).
theorem fwin {v b : ℕ} (hb : 1 < b) (hv : b < v ∧ v < (b+1)^2) :
    v.Coprime (Nat.factorial b) ↔ v.Prime := by
  constructor
  · intro hc
    have hfac := (Nat.coprime_factorial_iff (by omega : v ≠ 1)).mp hc
    by_contra h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) h
    have hle := Nat.pow_le_pow_left (by omega : b+1 ≤ v.minFac) 2
    omega
  · intro hp
    exact hp.coprime_factorial_of_lt hv.1

/-- Fast primality test, correct below 251001. -/
def fp (v : ℕ) : Bool :=
  if v < 4 then decide (2 ≤ v)
  else if v < 16 then Nat.gcd v (Nat.factorial 3) == 1
  else if v < 196 then Nat.gcd v (Nat.factorial 13) == 1
  else if v < 30625 then Nat.gcd v (Nat.factorial 174) == 1
  else Nat.gcd v (Nat.factorial 500) == 1

theorem fp_iff {v : ℕ} (hv : v < 251001) : fp v = true ↔ v.Prime := by
  unfold fp
  split_ifs with h1 h2 h3 h4
  · rw [decide_eq_true_iff]
    interval_cases v <;> decide
  · rw [beq_iff_eq]; exact fwin (by norm_num) ⟨by omega, by norm_num; omega⟩
  · rw [beq_iff_eq]; exact fwin (by norm_num) ⟨by omega, by norm_num; omega⟩
  · rw [beq_iff_eq]; exact fwin (by norm_num) ⟨by omega, by norm_num; omega⟩
  · rw [beq_iff_eq]; exact fwin (by norm_num) ⟨by omega, by norm_num; omega⟩

/-- Prime indicator for small numbers. -/
def ind0 (v : ℕ) : ℕ := if fp v then 1 else 0

theorem ind0_ok (v : ℕ) (_ : 0 ≤ v) (h2 : v < 251001) : ind0 v = if v.Prime then 1 else 0 := by
  unfold ind0
  have hf := fp_iff h2
  by_cases hp : v.Prime
  · rw [if_pos (hf.mpr hp), if_pos hp]
  · have hn : ¬ fp v = true := fun h => hp (hf.mp h)
    rw [if_neg hn, if_neg hp]

/-- Prime indicator on the window (174, 30625): 1 / gcd v 174!. -/
def ind174 (v : ℕ) : ℕ := 1 / Nat.gcd v (Nat.factorial 174)

theorem ind174_ok (v : ℕ) (h1 : 175 ≤ v) (h2 : v < 30625) :
    ind174 v = if v.Prime then 1 else 0 := by
  unfold ind174
  have hw := fwin (v := v) (b := 174) (by norm_num) ⟨by omega, by norm_num; omega⟩
  have hpos : 0 < Nat.gcd v (Nat.factorial 174) := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hp : v.Prime
  · rw [if_pos hp]
    have hc : Nat.gcd v (Nat.factorial 174) = 1 := hw.mpr hp
    rw [hc]
  · rw [if_neg hp]
    have hc : Nat.gcd v (Nat.factorial 174) ≠ 1 := fun h => hp (hw.mp h)
    exact Nat.div_eq_of_lt (by omega)

/-- Sum of an indicator over [a, a + l). -/
def cntI (ind : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => cntI ind a l + ind (a + l)

theorem cntI_eq (ind : ℕ → ℕ) (lo hi : ℕ)
    (hind : ∀ v, lo ≤ v → v < hi → ind v = if v.Prime then 1 else 0)
    (a l : ℕ) (h1 : lo ≤ a) (h2 : a + l ≤ hi) :
    cntI ind a l = Nat.count (fun j => Nat.Prime (a + j)) l := by
  induction l with
  | zero => simp [cntI]
  | succ l ih =>
    rw [cntI, Nat.count_succ, ih (by omega), hind (a + l) (by omega) (by omega)]

theorem pc_step (m d : ℕ) :
    Nat.primeCounting (m + d) =
      Nat.primeCounting m + Nat.count (fun j => Nat.Prime (m + 1 + j)) d := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show m + d + 1 = (m + 1) + d by omega, Nat.count_add]

/-- Checks a sorted list of claimed values of the prime counting function. -/
def chainI (ind : ℕ → ℕ) (hi : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | m, c, e :: rest =>
    (decide (m ≤ e.1) && decide (e.1 < hi) && e.2 == c + cntI ind (m+1) (e.1 - m)) &&
      chainI ind hi e.1 e.2 rest

theorem chainI_sound (ind : ℕ → ℕ) (lo hi : ℕ)
    (hind : ∀ v, lo ≤ v → v < hi → ind v = if v.Prime then 1 else 0) :
    ∀ (L : List (ℕ × ℕ)) (m c : ℕ), lo ≤ m + 1 → Nat.primeCounting m = c →
    chainI ind hi m c L = true → ∀ e ∈ L, Nat.primeCounting e.1 = e.2 := by
  intro L
  induction L with
  | nil => intro m c _ _ _ e he; simp at he
  | cons e rest ih =>
    intro m c hlo hm hc
    simp only [chainI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have he : Nat.primeCounting e.1 = e.2 := by
      have hs := pc_step m (e.1 - m)
      rw [Nat.add_sub_cancel' h1] at hs
      rw [hs, hm, h3, cntI_eq ind lo hi hind _ _ hlo (by omega)]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact ih e.1 e.2 (by omega) he h4 x hx

theorem two_le (n k1 k2 : ℕ) (h1 : 1 ≤ k1) (h12 : k1 < k2) (h2 : k2 < n)
    (p1 : Nat.Prime (n ^ 2 - Nat.primeCounting (k1 * n)))
    (p2 : Nat.Prime (n ^ 2 - Nat.primeCounting (k2 * n))) :
    2 ≤ OeisA238568.a n := by
  unfold OeisA238568.a
  have hsub : ({k1, k2} : Finset ℕ) ⊆
      (Finset.Ico 1 n).filter (fun k => Nat.Prime (n ^ 2 - Nat.primeCounting (k * n))) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rcases hx with rfl | rfl
    · exact ⟨⟨h1, by omega⟩, p1⟩
    · exact ⟨⟨by omega, h2⟩, p2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega)] at hc
  exact hc

/-- Binary search trees of (point, prime count) pairs. -/
inductive PT where
  | leaf : PT
  | node : PT → ℕ → ℕ → PT → PT

def PT.find : PT → ℕ → Option ℕ
  | PT.leaf, _ => none
  | PT.node l k v r, m => if m < k then l.find m else if k < m then r.find m else some v

def PT.toL : PT → List (ℕ × ℕ) → List (ℕ × ℕ)
  | PT.leaf, acc => acc
  | PT.node l k v r, acc => l.toL ((k, v) :: r.toL acc)

theorem PT.mem_toL_acc : ∀ (t : PT) (acc : List (ℕ × ℕ)) (x : ℕ × ℕ),
    x ∈ acc → x ∈ t.toL acc := by
  intro t
  induction t with
  | leaf => intro acc x h; exact h
  | node l k v r ihl ihr =>
    intro acc x h
    exact ihl _ x (List.mem_cons_of_mem _ (ihr acc x h))

theorem PT.find_mem : ∀ (t : PT) (m v : ℕ) (acc : List (ℕ × ℕ)),
    t.find m = some v → (m, v) ∈ t.toL acc := by
  intro t
  induction t with
  | leaf => intro m v acc h; simp [PT.find] at h
  | node l k w r ihl ihr =>
    intro m v acc h
    simp only [PT.find] at h
    simp only [PT.toL]
    split_ifs at h with h1 h2
    · exact ihl m v _ h
    · exact PT.mem_toL_acc l _ _ (List.mem_cons_of_mem _ (ihr m v acc h))
    · have hmk : m = k := by omega
      subst hmk
      simp only [Option.some.injEq] at h
      subst h
      exact PT.mem_toL_acc l _ _ (by simp)

set_option maxRecDepth 100000 in
def S0 : List (ℕ × ℕ) := [
  (12, 5), (13, 6), (14, 6), (15, 6), (18, 7), (19, 8), (20, 8), (21, 8), (22, 8), (32, 11),
  (36, 11), (38, 12), (39, 12), (44, 14), (45, 14), (48, 15), (52, 15), (60, 17), (71, 20), (72, 20),
  (76, 21), (84, 23), (88, 23), (93, 24), (95, 24), (102, 26), (104, 27), (108, 28), (110, 29), (112, 29),
  (113, 30), (115, 30), (116, 30), (122, 30), (133, 32), (134, 32), (135, 32), (136, 32), (138, 33), (162, 37),
  (165, 38), (170, 39), (174, 40)]

set_option maxRecDepth 100000 in
def S1 : List (ℕ × ℕ) := [
  (180, 41), (181, 42), (184, 42), (185, 42), (186, 42), (192, 43), (196, 44), (198, 45), (210, 46), (216, 47),
  (220, 47), (223, 48), (225, 48), (226, 48), (229, 50), (231, 50), (236, 51), (242, 53), (244, 53), (250, 53),
  (258, 55), (265, 56), (267, 56), (273, 58), (276, 58), (280, 59), (281, 60), (288, 61), (294, 62), (296, 62),
  (297, 62), (300, 62), (301, 62), (302, 62), (303, 62), (305, 62), (306, 62), (321, 66), (325, 66), (329, 66),
  (336, 67), (337, 68), (338, 68), (342, 68), (351, 70), (364, 72), (365, 72), (372, 73), (375, 74), (380, 75),
  (390, 77), (412, 80), (429, 82), (432, 83), (435, 84), (452, 87), (456, 87), (459, 88), (462, 89), (481, 92),
  (484, 92), (486, 92), (488, 93), (490, 93), (506, 96), (508, 96), (516, 97), (522, 98), (532, 99), (550, 101),
  (552, 101), (559, 102), (560, 102), (574, 105), (576, 105), (588, 107), (592, 107), (595, 108), (596, 108), (598, 108),
  (600, 109), (604, 110), (606, 110), (608, 111), (612, 111), (615, 112), (618, 113), (620, 114), (625, 114), (636, 115),
  (644, 117), (646, 117), (656, 119), (675, 122), (676, 122), (690, 124), (692, 125), (696, 125), (705, 126), (724, 128),
  (725, 128), (726, 128), (728, 129), (730, 129), (732, 129), (740, 131), (749, 132), (762, 135), (768, 135), (776, 137),
  (780, 137), (784, 137), (786, 137), (788, 138), (789, 138), (790, 138), (795, 138), (810, 140), (816, 141), (824, 143),
  (826, 143), (845, 146), (847, 146), (849, 146), (850, 146), (854, 147), (856, 147), (860, 149), (866, 150), (869, 150),
  (871, 150), (872, 150), (876, 150), (903, 154), (910, 155), (913, 156), (924, 157), (940, 159), (955, 162), (957, 162),
  (965, 162), (966, 162), (973, 164), (975, 164), (990, 166), (992, 167), (994, 167), (1003, 168), (1015, 170), (1016, 170),
  (1020, 171), (1032, 173), (1044, 175), (1050, 176), (1056, 177), (1060, 177), (1062, 178), (1064, 179), (1079, 180), (1104, 185),
  (1110, 186), (1127, 188), (1140, 189), (1150, 189), (1160, 191), (1169, 192), (1176, 193), (1183, 194), (1185, 194), (1192, 195),
  (1204, 197), (1206, 197), (1210, 197), (1212, 197), (1224, 200), (1227, 200), (1228, 200), (1230, 201), (1233, 202), (1236, 202),
  (1240, 203), (1246, 203), (1248, 203), (1260, 205), (1280, 207), (1290, 209), (1292, 210), (1293, 210), (1302, 212), (1320, 215),
  (1325, 216), (1332, 217), (1350, 217), (1365, 218), (1370, 219), (1372, 219), (1377, 220)]

set_option maxRecDepth 100000 in
def S2 : List (ℕ × ℕ) := [
  (1386, 221), (1400, 222), (1410, 223), (1416, 223), (1425, 224), (1431, 226), (1434, 227), (1445, 228), (1446, 228), (1452, 230),
  (1470, 232), (1472, 233), (1476, 233), (1480, 233), (1504, 239), (1508, 239), (1513, 240), (1516, 240), (1530, 241), (1533, 242),
  (1535, 242), (1554, 245), (1573, 248), (1575, 248), (1576, 248), (1580, 249), (1584, 250), (1590, 250), (1593, 250), (1596, 250),
  (1600, 251), (1602, 252), (1603, 252), (1628, 258), (1633, 258), (1636, 258), (1638, 259), (1664, 261), (1666, 261), (1672, 263),
  (1674, 263), (1680, 263), (1692, 263), (1720, 267), (1730, 269), (1736, 270), (1737, 270), (1751, 272), (1780, 275), (1782, 275),
  (1791, 278), (1794, 278), (1795, 278), (1802, 279), (1815, 280), (1818, 280), (1834, 282), (1843, 282), (1844, 282), (1848, 283),
  (1860, 283), (1870, 285), (1876, 287), (1892, 290), (1904, 291), (1908, 292), (1911, 292), (1914, 293), (1920, 293), (1924, 293),
  (1926, 293), (1944, 295), (1958, 297), (1960, 297), (1972, 297), (1974, 298), (1980, 299), (1984, 299), (1988, 300), (1989, 300),
  (1990, 300), (1998, 302), (2000, 303), (2016, 305), (2024, 306), (2028, 307), (2030, 308), (2034, 308), (2040, 309), (2088, 315),
  (2091, 316), (2100, 317), (2160, 325), (2165, 326), (2175, 326), (2184, 327), (2198, 327), (2200, 327), (2205, 328), (2212, 329),
  (2215, 330), (2238, 332), (2240, 333), (2254, 335), (2256, 335), (2260, 335), (2296, 341), (2298, 342), (2310, 343), (2312, 344),
  (2336, 345), (2338, 345), (2350, 348), (2358, 350), (2367, 350), (2370, 350), (2394, 356), (2400, 357), (2408, 357), (2410, 357),
  (2415, 358), (2425, 360), (2429, 360), (2431, 360), (2436, 360), (2442, 362), (2443, 362), (2445, 362), (2448, 363), (2470, 365),
  (2475, 366), (2484, 367), (2508, 368), (2510, 368), (2512, 368), (2538, 370), (2555, 374), (2574, 375), (2576, 375), (2583, 376)]

set_option maxRecDepth 100000 in
def S3 : List (ℕ × ℕ) := [
  (2592, 377), (2618, 380), (2626, 381), (2632, 381), (2646, 382), (2652, 383), (2656, 383), (2664, 386), (2676, 387), (2694, 392),
  (2695, 392), (2696, 392), (2712, 395), (2730, 398), (2738, 399), (2750, 401), (2755, 402), (2760, 402), (2772, 403), (2780, 404),
  (2802, 408), (2808, 409), (2820, 410), (2821, 410), (2824, 410), (2826, 410), (2838, 412), (2844, 413), (2848, 413), (2850, 413),
  (2862, 416), (2870, 416), (2875, 416), (2877, 416), (2882, 417), (2884, 417), (2925, 422), (2964, 427), (2970, 428), (2976, 429),
  (2988, 429), (3002, 431), (3016, 432), (3038, 435), (3052, 437), (3056, 437), (3058, 437), (3060, 437), (3105, 442), (3150, 446),
  (3159, 446), (3160, 446), (3192, 452), (3195, 452), (3201, 452), (3206, 453), (3210, 454), (3213, 454), (3264, 461), (3278, 462),
  (3288, 462), (3312, 465), (3324, 468), (3325, 468), (3332, 470), (3341, 470), (3346, 471), (3348, 472), (3360, 473), (3375, 476),
  (3399, 478), (3408, 479), (3410, 479), (3422, 480), (3458, 483), (3480, 487), (3500, 489), (3540, 495), (3552, 497), (3556, 497),
  (3573, 500), (3580, 500), (3591, 502), (3600, 503), (3624, 507), (3672, 512), (3674, 513), (3690, 514), (3692, 515), (3696, 515),
  (3720, 519), (3724, 519), (3768, 524), (3772, 525), (3776, 525), (3796, 527)]

set_option maxRecDepth 100000 in
def S4 : List (ℕ × ℕ) := [
  (3843, 532), (3850, 533), (3864, 536), (3885, 538), (3888, 538), (3894, 539), (3900, 539), (3906, 539), (3927, 544), (3948, 548),
  (3951, 548), (4002, 551), (4020, 555), (4026, 556), (4032, 557), (4046, 557), (4048, 557), (4059, 560), (4104, 565), (4113, 566),
  (4114, 566), (4121, 566), (4142, 570), (4176, 573), (4185, 574), (4202, 575), (4220, 578), (4239, 580), (4250, 582), (4260, 584),
  (4302, 590), (4303, 590), (4308, 590), (4325, 590), (4340, 593), (4365, 596), (4367, 596), (4371, 596), (4411, 600), (4425, 602),
  (4433, 602), (4437, 602), (4452, 605), (4459, 606), (4460, 606), (4488, 609), (4515, 612), (4532, 615), (4560, 617), (4564, 618),
  (4589, 620), (4592, 621), (4599, 622), (4608, 623), (4641, 626), (4646, 627), (4648, 627), (4686, 633), (4704, 635), (4706, 635),
  (4708, 635), (4710, 635), (4712, 635), (4720, 635), (4730, 638), (4731, 638), (4750, 639), (4785, 642), (4788, 643), (4790, 644),
  (4833, 650), (4842, 650), (4843, 650), (4848, 650), (4851, 650), (4858, 650), (4862, 651), (4895, 654), (4917, 656), (4920, 657),
  (4928, 657), (4930, 657), (4932, 658), (4950, 661), (4979, 666), (4980, 666), (4998, 668)]

set_option maxRecDepth 100000 in
def S5 : List (ℕ × ℕ) := [
  (5004, 670), (5015, 672), (5025, 674), (5037, 674), (5060, 677), (5068, 677), (5070, 677), (5112, 683), (5115, 684), (5117, 684),
  (5124, 685), (5130, 685), (5200, 692), (5203, 692), (5220, 693), (5232, 695), (5244, 697), (5263, 698), (5265, 698), (5270, 698),
  (5271, 698), (5292, 701), (5324, 705), (5340, 706), (5357, 708), (5363, 708), (5388, 710), (5408, 713), (5415, 714), (5432, 717),
  (5434, 717), (5478, 723), (5488, 725), (5496, 725), (5532, 732), (5543, 732), (5556, 732), (5565, 734), (5572, 735), (5592, 738),
  (5604, 738), (5658, 745), (5715, 752), (5720, 753), (5742, 755), (5772, 757), (5780, 758), (5796, 760), (5814, 763), (5838, 765),
  (5848, 767), (5856, 769), (5859, 770), (5902, 776), (5910, 777), (5943, 780), (5976, 781), (6000, 783), (6030, 786), (6090, 794),
  (6120, 797), (6137, 800), (6156, 802), (6182, 804), (6202, 806)]

set_option maxRecDepth 100000 in
def S6 : List (ℕ × ℕ) := [
  (6213, 808), (6240, 811), (6258, 813), (6264, 814), (6270, 815), (6342, 825), (6345, 826), (6426, 835), (6435, 836), (6479, 840),
  (6656, 857), (6698, 863), (6750, 869), (6768, 871), (6784, 873), (6802, 875), (6818, 876), (6834, 880), (6859, 882), (6864, 883),
  (6900, 887), (6963, 894), (6975, 896), (7020, 903), (7040, 905), (7050, 906), (7123, 912), (7150, 914), (7200, 919), (7220, 923),
  (7245, 926), (7260, 928), (7290, 929), (7315, 932), (7334, 935), (7371, 938), (7383, 938), (7391, 938), (7434, 942)]

set_option maxRecDepth 100000 in
def S7 : List (ℕ × ℕ) := [
  (7452, 943), (7521, 952), (7524, 953), (7707, 978), (7710, 978), (7740, 981), (7758, 984), (7776, 985), (7790, 986), (7808, 987),
  (7831, 990), (7833, 990), (7856, 992), (7857, 992), (7860, 992), (7866, 992), (8000, 1007), (8004, 1007), (8020, 1010), (8029, 1010),
  (8036, 1010), (8070, 1014), (8075, 1014), (8094, 1018), (8106, 1019), (8126, 1022), (8127, 1022), (8136, 1022), (8143, 1022), (8150, 1023),
  (8172, 1026), (8265, 1036), (8272, 1037), (8316, 1043), (8388, 1050), (8400, 1051), (8432, 1055), (8466, 1058), (8494, 1059), (8568, 1067),
  (8626, 1073), (8780, 1094)]

set_option maxRecDepth 100000 in
def S8 : List (ℕ × ℕ) := [
  (8788, 1095), (8875, 1106), (8888, 1107), (8910, 1108), (8924, 1109), (8946, 1112), (8947, 1112), (9000, 1117), (9006, 1118), (9108, 1129),
  (9196, 1139), (9212, 1142), (9215, 1142), (9291, 1150), (9324, 1154), (9348, 1157), (9372, 1159), (9408, 1163), (9435, 1168), (9462, 1171),
  (9570, 1183), (9599, 1184), (9641, 1190), (9706, 1197), (9780, 1205), (9856, 1215), (9870, 1217), (9880, 1218), (9943, 1226), (9945, 1226),
  (9947, 1226), (9950, 1227), (9964, 1227), (9988, 1229)]

set_option maxRecDepth 100000 in
def S9 : List (ℕ × ℕ) := [
  (9990, 1229), (9996, 1229), (10184, 1251), (10235, 1254), (10260, 1258), (10290, 1262), (10296, 1262), (10329, 1266), (10332, 1267), (10370, 1272),
  (10373, 1272), (10375, 1272), (10604, 1293), (10642, 1298), (10643, 1298), (10875, 1322), (10920, 1327), (10972, 1331), (11004, 1336), (11050, 1338),
  (11115, 1346), (11136, 1349), (11151, 1350), (11184, 1355), (11232, 1357)]

set_option maxRecDepth 100000 in
def S10 : List (ℕ × ℕ) := [
  (11339, 1370), (11376, 1373), (11517, 1388), (11590, 1394), (11596, 1395), (11676, 1400), (11750, 1409), (11760, 1409), (11772, 1409), (11788, 1412),
  (11997, 1438), (12121, 1452), (12128, 1452), (12272, 1467), (12288, 1469), (12375, 1476), (12462, 1487)]

set_option maxRecDepth 100000 in
def S11 : List (ℕ × ℕ) := [
  (12540, 1497), (12768, 1523), (12798, 1525), (13090, 1556), (13294, 1578), (13427, 1592), (13720, 1622)]

set_option maxRecDepth 100000 in
def S12 : List (ℕ × ℕ) := [
  (13857, 1636), (13959, 1648), (13995, 1650), (14064, 1658), (14070, 1658), (14091, 1662), (14098, 1662), (14152, 1665), (14326, 1680), (14626, 1711),
  (14858, 1740), (14949, 1750)]

set_option maxRecDepth 100000 in
def S13 : List (ℕ × ℕ) := [
  (14976, 1753), (15125, 1766), (15200, 1775), (15345, 1792), (15378, 1797), (15400, 1799), (15538, 1812), (15834, 1847), (16134, 1877), (16206, 1883)]

set_option maxRecDepth 100000 in
def S14 : List (ℕ × ℕ) := [
  (16308, 1892), (16383, 1900), (16531, 1914), (16728, 1933), (16826, 1941), (16929, 1952), (17073, 1968), (17373, 1996), (17458, 2007)]

set_option maxRecDepth 100000 in
def S15 : List (ℕ × ℕ) := [
  (17758, 2038), (18058, 2069), (18179, 2082), (18278, 2094), (18578, 2125), (18878, 2149)]

set_option maxRecDepth 100000 in
def S16 : List (ℕ × ℕ) := [
  (19178, 2174), (19229, 2180), (19529, 2214), (19710, 2231), (19924, 2252), (20224, 2286)]

set_option maxRecDepth 100000 in
def S17 : List (ℕ × ℕ) := [
  (20524, 2316), (20824, 2344), (21120, 2373), (21420, 2405), (21624, 2429)]

set_option maxRecDepth 100000 in
def S18 : List (ℕ × ℕ) := [
  (21924, 2457), (22224, 2489), (22507, 2516), (22807, 2548), (23107, 2580)]

set_option maxRecDepth 100000 in
def S19 : List (ℕ × ℕ) := [
  (23407, 2607), (23408, 2607), (23450, 2610), (23453, 2610), (23485, 2612), (23785, 2645), (23814, 2648), (24114, 2685), (24414, 2710)]

set_option maxRecDepth 100000 in
def S20 : List (ℕ × ℕ) := [
  (24696, 2734), (24996, 2762), (25140, 2774), (25440, 2804), (25740, 2833)]

set_option maxRecDepth 100000 in
def S21 : List (ℕ × ℕ) := [
  (26040, 2864), (26340, 2894), (26523, 2912), (26823, 2942), (27123, 2974)]

set_option maxRecDepth 100000 in
def S22 : List (ℕ × ℕ) := [
  (27423, 2996), (27723, 3022), (28023, 3057), (28323, 3085)]

set_option maxRecDepth 100000 in
def S23 : List (ℕ × ℕ) := [
  (28623, 3116), (28923, 3148), (28942, 3150), (28969, 3152), (29269, 3181), (29569, 3209)]

set_option maxRecDepth 100000 in
def S24 : List (ℕ × ℕ) := [
  (29869, 3235), (30169, 3263), (30469, 3290), (30500, 3293)]

def P : List (ℕ × ℕ) := S0 ++ (S1 ++ (S2 ++ (S3 ++ (S4 ++ (S5 ++ (S6 ++ (S7 ++ (S8 ++ (S9 ++ (S10 ++ (S11 ++ (S12 ++ (S13 ++ (S14 ++ (S15 ++ (S16 ++ (S17 ++ (S18 ++ (S19 ++ (S20 ++ (S21 ++ (S22 ++ (S23 ++ (S24))))))))))))))))))))))))

set_option maxHeartbeats 4000000 in
theorem allPts : ∀ e ∈ P, Nat.primeCounting e.1 = e.2 := by
  have s0 := chainI_sound ind0 0 251001 ind0_ok S0 0 0 (by norm_num) (by decide) (by decide +kernel)
  have b1 : Nat.primeCounting 174 = 40 := s0 (174, 40) (by decide +kernel)
  have s1 := chainI_sound ind174 175 30625 ind174_ok S1 174 40 (by norm_num) b1 (by decide +kernel)
  have b2 : Nat.primeCounting 1377 = 220 := s1 (1377, 220) (by decide +kernel)
  have s2 := chainI_sound ind174 175 30625 ind174_ok S2 1377 220 (by norm_num) b2 (by decide +kernel)
  have b3 : Nat.primeCounting 2583 = 376 := s2 (2583, 376) (by decide +kernel)
  have s3 := chainI_sound ind174 175 30625 ind174_ok S3 2583 376 (by norm_num) b3 (by decide +kernel)
  have b4 : Nat.primeCounting 3796 = 527 := s3 (3796, 527) (by decide +kernel)
  have s4 := chainI_sound ind174 175 30625 ind174_ok S4 3796 527 (by norm_num) b4 (by decide +kernel)
  have b5 : Nat.primeCounting 4998 = 668 := s4 (4998, 668) (by decide +kernel)
  have s5 := chainI_sound ind174 175 30625 ind174_ok S5 4998 668 (by norm_num) b5 (by decide +kernel)
  have b6 : Nat.primeCounting 6202 = 806 := s5 (6202, 806) (by decide +kernel)
  have s6 := chainI_sound ind174 175 30625 ind174_ok S6 6202 806 (by norm_num) b6 (by decide +kernel)
  have b7 : Nat.primeCounting 7434 = 942 := s6 (7434, 942) (by decide +kernel)
  have s7 := chainI_sound ind174 175 30625 ind174_ok S7 7434 942 (by norm_num) b7 (by decide +kernel)
  have b8 : Nat.primeCounting 8780 = 1094 := s7 (8780, 1094) (by decide +kernel)
  have s8 := chainI_sound ind174 175 30625 ind174_ok S8 8780 1094 (by norm_num) b8 (by decide +kernel)
  have b9 : Nat.primeCounting 9988 = 1229 := s8 (9988, 1229) (by decide +kernel)
  have s9 := chainI_sound ind174 175 30625 ind174_ok S9 9988 1229 (by norm_num) b9 (by decide +kernel)
  have b10 : Nat.primeCounting 11232 = 1357 := s9 (11232, 1357) (by decide +kernel)
  have s10 := chainI_sound ind174 175 30625 ind174_ok S10 11232 1357 (by norm_num) b10 (by decide +kernel)
  have b11 : Nat.primeCounting 12462 = 1487 := s10 (12462, 1487) (by decide +kernel)
  have s11 := chainI_sound ind174 175 30625 ind174_ok S11 12462 1487 (by norm_num) b11 (by decide +kernel)
  have b12 : Nat.primeCounting 13720 = 1622 := s11 (13720, 1622) (by decide +kernel)
  have s12 := chainI_sound ind174 175 30625 ind174_ok S12 13720 1622 (by norm_num) b12 (by decide +kernel)
  have b13 : Nat.primeCounting 14949 = 1750 := s12 (14949, 1750) (by decide +kernel)
  have s13 := chainI_sound ind174 175 30625 ind174_ok S13 14949 1750 (by norm_num) b13 (by decide +kernel)
  have b14 : Nat.primeCounting 16206 = 1883 := s13 (16206, 1883) (by decide +kernel)
  have s14 := chainI_sound ind174 175 30625 ind174_ok S14 16206 1883 (by norm_num) b14 (by decide +kernel)
  have b15 : Nat.primeCounting 17458 = 2007 := s14 (17458, 2007) (by decide +kernel)
  have s15 := chainI_sound ind174 175 30625 ind174_ok S15 17458 2007 (by norm_num) b15 (by decide +kernel)
  have b16 : Nat.primeCounting 18878 = 2149 := s15 (18878, 2149) (by decide +kernel)
  have s16 := chainI_sound ind174 175 30625 ind174_ok S16 18878 2149 (by norm_num) b16 (by decide +kernel)
  have b17 : Nat.primeCounting 20224 = 2286 := s16 (20224, 2286) (by decide +kernel)
  have s17 := chainI_sound ind174 175 30625 ind174_ok S17 20224 2286 (by norm_num) b17 (by decide +kernel)
  have b18 : Nat.primeCounting 21624 = 2429 := s17 (21624, 2429) (by decide +kernel)
  have s18 := chainI_sound ind174 175 30625 ind174_ok S18 21624 2429 (by norm_num) b18 (by decide +kernel)
  have b19 : Nat.primeCounting 23107 = 2580 := s18 (23107, 2580) (by decide +kernel)
  have s19 := chainI_sound ind174 175 30625 ind174_ok S19 23107 2580 (by norm_num) b19 (by decide +kernel)
  have b20 : Nat.primeCounting 24414 = 2710 := s19 (24414, 2710) (by decide +kernel)
  have s20 := chainI_sound ind174 175 30625 ind174_ok S20 24414 2710 (by norm_num) b20 (by decide +kernel)
  have b21 : Nat.primeCounting 25740 = 2833 := s20 (25740, 2833) (by decide +kernel)
  have s21 := chainI_sound ind174 175 30625 ind174_ok S21 25740 2833 (by norm_num) b21 (by decide +kernel)
  have b22 : Nat.primeCounting 27123 = 2974 := s21 (27123, 2974) (by decide +kernel)
  have s22 := chainI_sound ind174 175 30625 ind174_ok S22 27123 2974 (by norm_num) b22 (by decide +kernel)
  have b23 : Nat.primeCounting 28323 = 3085 := s22 (28323, 3085) (by decide +kernel)
  have s23 := chainI_sound ind174 175 30625 ind174_ok S23 28323 3085 (by norm_num) b23 (by decide +kernel)
  have b24 : Nat.primeCounting 29569 = 3209 := s23 (29569, 3209) (by decide +kernel)
  have s24 := chainI_sound ind174 175 30625 ind174_ok S24 29569 3209 (by norm_num) b24 (by decide +kernel)
  intro e he
  unfold P at he
  rcases List.mem_append.mp he with h | he
  · exact s0 e h
  rcases List.mem_append.mp he with h | he
  · exact s1 e h
  rcases List.mem_append.mp he with h | he
  · exact s2 e h
  rcases List.mem_append.mp he with h | he
  · exact s3 e h
  rcases List.mem_append.mp he with h | he
  · exact s4 e h
  rcases List.mem_append.mp he with h | he
  · exact s5 e h
  rcases List.mem_append.mp he with h | he
  · exact s6 e h
  rcases List.mem_append.mp he with h | he
  · exact s7 e h
  rcases List.mem_append.mp he with h | he
  · exact s8 e h
  rcases List.mem_append.mp he with h | he
  · exact s9 e h
  rcases List.mem_append.mp he with h | he
  · exact s10 e h
  rcases List.mem_append.mp he with h | he
  · exact s11 e h
  rcases List.mem_append.mp he with h | he
  · exact s12 e h
  rcases List.mem_append.mp he with h | he
  · exact s13 e h
  rcases List.mem_append.mp he with h | he
  · exact s14 e h
  rcases List.mem_append.mp he with h | he
  · exact s15 e h
  rcases List.mem_append.mp he with h | he
  · exact s16 e h
  rcases List.mem_append.mp he with h | he
  · exact s17 e h
  rcases List.mem_append.mp he with h | he
  · exact s18 e h
  rcases List.mem_append.mp he with h | he
  · exact s19 e h
  rcases List.mem_append.mp he with h | he
  · exact s20 e h
  rcases List.mem_append.mp he with h | he
  · exact s21 e h
  rcases List.mem_append.mp he with h | he
  · exact s22 e h
  rcases List.mem_append.mp he with h | he
  · exact s23 e h
  exact s24 e he

set_option maxRecDepth 100000 in
def T : PT := (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 12 5 PT.leaf) 13 6 (PT.node PT.leaf 14 6 PT.leaf)) 15 6 (PT.node (PT.node PT.leaf 18 7 PT.leaf) 19 8 PT.leaf)) 20 8 (PT.node (PT.node (PT.node PT.leaf 21 8 PT.leaf) 22 8 (PT.node PT.leaf 32 11 PT.leaf)) 36 11 (PT.node (PT.node PT.leaf 38 12 PT.leaf) 39 12 PT.leaf))) 44 14 (PT.node (PT.node (PT.node (PT.node PT.leaf 45 14 PT.leaf) 48 15 (PT.node PT.leaf 52 15 PT.leaf)) 60 17 (PT.node (PT.node PT.leaf 71 20 PT.leaf) 72 20 PT.leaf)) 76 21 (PT.node (PT.node (PT.node PT.leaf 84 23 PT.leaf) 88 23 (PT.node PT.leaf 93 24 PT.leaf)) 95 24 (PT.node (PT.node PT.leaf 102 26 PT.leaf) 104 27 PT.leaf)))) 108 28 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 110 29 PT.leaf) 112 29 (PT.node PT.leaf 113 30 PT.leaf)) 115 30 (PT.node (PT.node PT.leaf 116 30 PT.leaf) 122 30 PT.leaf)) 133 32 (PT.node (PT.node (PT.node PT.leaf 134 32 PT.leaf) 135 32 (PT.node PT.leaf 136 32 PT.leaf)) 138 33 (PT.node (PT.node PT.leaf 162 37 PT.leaf) 165 38 PT.leaf))) 170 39 (PT.node (PT.node (PT.node (PT.node PT.leaf 174 40 PT.leaf) 180 41 (PT.node PT.leaf 181 42 PT.leaf)) 184 42 (PT.node (PT.node PT.leaf 185 42 PT.leaf) 186 42 PT.leaf)) 192 43 (PT.node (PT.node (PT.node PT.leaf 196 44 PT.leaf) 198 45 PT.leaf) 210 46 (PT.node (PT.node PT.leaf 216 47 PT.leaf) 220 47 PT.leaf))))) 223 48 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 225 48 PT.leaf) 226 48 (PT.node PT.leaf 229 50 PT.leaf)) 231 50 (PT.node (PT.node PT.leaf 236 51 PT.leaf) 242 53 PT.leaf)) 244 53 (PT.node (PT.node (PT.node PT.leaf 250 53 PT.leaf) 258 55 (PT.node PT.leaf 265 56 PT.leaf)) 267 56 (PT.node (PT.node PT.leaf 273 58 PT.leaf) 276 58 PT.leaf))) 280 59 (PT.node (PT.node (PT.node (PT.node PT.leaf 281 60 PT.leaf) 288 61 (PT.node PT.leaf 294 62 PT.leaf)) 296 62 (PT.node (PT.node PT.leaf 297 62 PT.leaf) 300 62 PT.leaf)) 301 62 (PT.node (PT.node (PT.node PT.leaf 302 62 PT.leaf) 303 62 (PT.node PT.leaf 305 62 PT.leaf)) 306 62 (PT.node (PT.node PT.leaf 321 66 PT.leaf) 325 66 PT.leaf)))) 329 66 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 336 67 PT.leaf) 337 68 (PT.node PT.leaf 338 68 PT.leaf)) 342 68 (PT.node (PT.node PT.leaf 351 70 PT.leaf) 364 72 PT.leaf)) 365 72 (PT.node (PT.node (PT.node PT.leaf 372 73 PT.leaf) 375 74 (PT.node PT.leaf 380 75 PT.leaf)) 390 77 (PT.node (PT.node PT.leaf 412 80 PT.leaf) 429 82 PT.leaf))) 432 83 (PT.node (PT.node (PT.node (PT.node PT.leaf 435 84 PT.leaf) 452 87 (PT.node PT.leaf 456 87 PT.leaf)) 459 88 (PT.node (PT.node PT.leaf 462 89 PT.leaf) 481 92 PT.leaf)) 484 92 (PT.node (PT.node (PT.node PT.leaf 486 92 PT.leaf) 488 93 PT.leaf) 490 93 (PT.node (PT.node PT.leaf 506 96 PT.leaf) 508 96 PT.leaf)))))) 516 97 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 522 98 PT.leaf) 532 99 (PT.node PT.leaf 550 101 PT.leaf)) 552 101 (PT.node (PT.node PT.leaf 559 102 PT.leaf) 560 102 PT.leaf)) 574 105 (PT.node (PT.node (PT.node PT.leaf 576 105 PT.leaf) 588 107 (PT.node PT.leaf 592 107 PT.leaf)) 595 108 (PT.node (PT.node PT.leaf 596 108 PT.leaf) 598 108 PT.leaf))) 600 109 (PT.node (PT.node (PT.node (PT.node PT.leaf 604 110 PT.leaf) 606 110 (PT.node PT.leaf 608 111 PT.leaf)) 612 111 (PT.node (PT.node PT.leaf 615 112 PT.leaf) 618 113 PT.leaf)) 620 114 (PT.node (PT.node (PT.node PT.leaf 625 114 PT.leaf) 636 115 (PT.node PT.leaf 644 117 PT.leaf)) 646 117 (PT.node (PT.node PT.leaf 656 119 PT.leaf) 675 122 PT.leaf)))) 676 122 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 690 124 PT.leaf) 692 125 (PT.node PT.leaf 696 125 PT.leaf)) 705 126 (PT.node (PT.node PT.leaf 724 128 PT.leaf) 725 128 PT.leaf)) 726 128 (PT.node (PT.node (PT.node PT.leaf 728 129 PT.leaf) 730 129 (PT.node PT.leaf 732 129 PT.leaf)) 740 131 (PT.node (PT.node PT.leaf 749 132 PT.leaf) 762 135 PT.leaf))) 768 135 (PT.node (PT.node (PT.node (PT.node PT.leaf 776 137 PT.leaf) 780 137 (PT.node PT.leaf 784 137 PT.leaf)) 786 137 (PT.node (PT.node PT.leaf 788 138 PT.leaf) 789 138 PT.leaf)) 790 138 (PT.node (PT.node (PT.node PT.leaf 795 138 PT.leaf) 810 140 PT.leaf) 816 141 (PT.node (PT.node PT.leaf 824 143 PT.leaf) 826 143 PT.leaf))))) 845 146 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 847 146 PT.leaf) 849 146 (PT.node PT.leaf 850 146 PT.leaf)) 854 147 (PT.node (PT.node PT.leaf 856 147 PT.leaf) 860 149 PT.leaf)) 866 150 (PT.node (PT.node (PT.node PT.leaf 869 150 PT.leaf) 871 150 (PT.node PT.leaf 872 150 PT.leaf)) 876 150 (PT.node (PT.node PT.leaf 903 154 PT.leaf) 910 155 PT.leaf))) 913 156 (PT.node (PT.node (PT.node (PT.node PT.leaf 924 157 PT.leaf) 940 159 (PT.node PT.leaf 955 162 PT.leaf)) 957 162 (PT.node (PT.node PT.leaf 965 162 PT.leaf) 966 162 PT.leaf)) 973 164 (PT.node (PT.node (PT.node PT.leaf 975 164 PT.leaf) 990 166 (PT.node PT.leaf 992 167 PT.leaf)) 994 167 (PT.node (PT.node PT.leaf 1003 168 PT.leaf) 1015 170 PT.leaf)))) 1016 170 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 1020 171 PT.leaf) 1032 173 (PT.node PT.leaf 1044 175 PT.leaf)) 1050 176 (PT.node (PT.node PT.leaf 1056 177 PT.leaf) 1060 177 PT.leaf)) 1062 178 (PT.node (PT.node (PT.node PT.leaf 1064 179 PT.leaf) 1079 180 (PT.node PT.leaf 1104 185 PT.leaf)) 1110 186 (PT.node (PT.node PT.leaf 1127 188 PT.leaf) 1140 189 PT.leaf))) 1150 189 (PT.node (PT.node (PT.node (PT.node PT.leaf 1160 191 PT.leaf) 1169 192 (PT.node PT.leaf 1176 193 PT.leaf)) 1183 194 (PT.node (PT.node PT.leaf 1185 194 PT.leaf) 1192 195 PT.leaf)) 1204 197 (PT.node (PT.node (PT.node PT.leaf 1206 197 PT.leaf) 1210 197 PT.leaf) 1212 197 (PT.node (PT.node PT.leaf 1224 200 PT.leaf) 1227 200 PT.leaf))))))) 1228 200 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 1230 201 PT.leaf) 1233 202 (PT.node PT.leaf 1236 202 PT.leaf)) 1240 203 (PT.node (PT.node PT.leaf 1246 203 PT.leaf) 1248 203 PT.leaf)) 1260 205 (PT.node (PT.node (PT.node PT.leaf 1280 207 PT.leaf) 1290 209 (PT.node PT.leaf 1292 210 PT.leaf)) 1293 210 (PT.node (PT.node PT.leaf 1302 212 PT.leaf) 1320 215 PT.leaf))) 1325 216 (PT.node (PT.node (PT.node (PT.node PT.leaf 1332 217 PT.leaf) 1350 217 (PT.node PT.leaf 1365 218 PT.leaf)) 1370 219 (PT.node (PT.node PT.leaf 1372 219 PT.leaf) 1377 220 PT.leaf)) 1386 221 (PT.node (PT.node (PT.node PT.leaf 1400 222 PT.leaf) 1410 223 (PT.node PT.leaf 1416 223 PT.leaf)) 1425 224 (PT.node (PT.node PT.leaf 1431 226 PT.leaf) 1434 227 PT.leaf)))) 1445 228 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 1446 228 PT.leaf) 1452 230 (PT.node PT.leaf 1470 232 PT.leaf)) 1472 233 (PT.node (PT.node PT.leaf 1476 233 PT.leaf) 1480 233 PT.leaf)) 1504 239 (PT.node (PT.node (PT.node PT.leaf 1508 239 PT.leaf) 1513 240 (PT.node PT.leaf 1516 240 PT.leaf)) 1530 241 (PT.node (PT.node PT.leaf 1533 242 PT.leaf) 1535 242 PT.leaf))) 1554 245 (PT.node (PT.node (PT.node (PT.node PT.leaf 1573 248 PT.leaf) 1575 248 (PT.node PT.leaf 1576 248 PT.leaf)) 1580 249 (PT.node (PT.node PT.leaf 1584 250 PT.leaf) 1590 250 PT.leaf)) 1593 250 (PT.node (PT.node (PT.node PT.leaf 1596 250 PT.leaf) 1600 251 PT.leaf) 1602 252 (PT.node (PT.node PT.leaf 1603 252 PT.leaf) 1628 258 PT.leaf))))) 1633 258 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 1636 258 PT.leaf) 1638 259 (PT.node PT.leaf 1664 261 PT.leaf)) 1666 261 (PT.node (PT.node PT.leaf 1672 263 PT.leaf) 1674 263 PT.leaf)) 1680 263 (PT.node (PT.node (PT.node PT.leaf 1692 263 PT.leaf) 1720 267 (PT.node PT.leaf 1730 269 PT.leaf)) 1736 270 (PT.node (PT.node PT.leaf 1737 270 PT.leaf) 1751 272 PT.leaf))) 1780 275 (PT.node (PT.node (PT.node (PT.node PT.leaf 1782 275 PT.leaf) 1791 278 (PT.node PT.leaf 1794 278 PT.leaf)) 1795 278 (PT.node (PT.node PT.leaf 1802 279 PT.leaf) 1815 280 PT.leaf)) 1818 280 (PT.node (PT.node (PT.node PT.leaf 1834 282 PT.leaf) 1843 282 (PT.node PT.leaf 1844 282 PT.leaf)) 1848 283 (PT.node (PT.node PT.leaf 1860 283 PT.leaf) 1870 285 PT.leaf)))) 1876 287 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 1892 290 PT.leaf) 1904 291 (PT.node PT.leaf 1908 292 PT.leaf)) 1911 292 (PT.node (PT.node PT.leaf 1914 293 PT.leaf) 1920 293 PT.leaf)) 1924 293 (PT.node (PT.node (PT.node PT.leaf 1926 293 PT.leaf) 1944 295 (PT.node PT.leaf 1958 297 PT.leaf)) 1960 297 (PT.node (PT.node PT.leaf 1972 297 PT.leaf) 1974 298 PT.leaf))) 1980 299 (PT.node (PT.node (PT.node (PT.node PT.leaf 1984 299 PT.leaf) 1988 300 (PT.node PT.leaf 1989 300 PT.leaf)) 1990 300 (PT.node (PT.node PT.leaf 1998 302 PT.leaf) 2000 303 PT.leaf)) 2016 305 (PT.node (PT.node (PT.node PT.leaf 2024 306 PT.leaf) 2028 307 PT.leaf) 2030 308 (PT.node (PT.node PT.leaf 2034 308 PT.leaf) 2040 309 PT.leaf)))))) 2088 315 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 2091 316 PT.leaf) 2100 317 (PT.node PT.leaf 2160 325 PT.leaf)) 2165 326 (PT.node (PT.node PT.leaf 2175 326 PT.leaf) 2184 327 PT.leaf)) 2198 327 (PT.node (PT.node (PT.node PT.leaf 2200 327 PT.leaf) 2205 328 (PT.node PT.leaf 2212 329 PT.leaf)) 2215 330 (PT.node (PT.node PT.leaf 2238 332 PT.leaf) 2240 333 PT.leaf))) 2254 335 (PT.node (PT.node (PT.node (PT.node PT.leaf 2256 335 PT.leaf) 2260 335 (PT.node PT.leaf 2296 341 PT.leaf)) 2298 342 (PT.node (PT.node PT.leaf 2310 343 PT.leaf) 2312 344 PT.leaf)) 2336 345 (PT.node (PT.node (PT.node PT.leaf 2338 345 PT.leaf) 2350 348 (PT.node PT.leaf 2358 350 PT.leaf)) 2367 350 (PT.node (PT.node PT.leaf 2370 350 PT.leaf) 2394 356 PT.leaf)))) 2400 357 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 2408 357 PT.leaf) 2410 357 (PT.node PT.leaf 2415 358 PT.leaf)) 2425 360 (PT.node (PT.node PT.leaf 2429 360 PT.leaf) 2431 360 PT.leaf)) 2436 360 (PT.node (PT.node (PT.node PT.leaf 2442 362 PT.leaf) 2443 362 (PT.node PT.leaf 2445 362 PT.leaf)) 2448 363 (PT.node (PT.node PT.leaf 2470 365 PT.leaf) 2475 366 PT.leaf))) 2484 367 (PT.node (PT.node (PT.node (PT.node PT.leaf 2508 368 PT.leaf) 2510 368 (PT.node PT.leaf 2512 368 PT.leaf)) 2538 370 (PT.node (PT.node PT.leaf 2555 374 PT.leaf) 2574 375 PT.leaf)) 2576 375 (PT.node (PT.node (PT.node PT.leaf 2583 376 PT.leaf) 2592 377 PT.leaf) 2618 380 (PT.node (PT.node PT.leaf 2626 381 PT.leaf) 2632 381 PT.leaf))))) 2646 382 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 2652 383 PT.leaf) 2656 383 (PT.node PT.leaf 2664 386 PT.leaf)) 2676 387 (PT.node (PT.node PT.leaf 2694 392 PT.leaf) 2695 392 PT.leaf)) 2696 392 (PT.node (PT.node (PT.node PT.leaf 2712 395 PT.leaf) 2730 398 (PT.node PT.leaf 2738 399 PT.leaf)) 2750 401 (PT.node (PT.node PT.leaf 2755 402 PT.leaf) 2760 402 PT.leaf))) 2772 403 (PT.node (PT.node (PT.node (PT.node PT.leaf 2780 404 PT.leaf) 2802 408 (PT.node PT.leaf 2808 409 PT.leaf)) 2820 410 (PT.node (PT.node PT.leaf 2821 410 PT.leaf) 2824 410 PT.leaf)) 2826 410 (PT.node (PT.node (PT.node PT.leaf 2838 412 PT.leaf) 2844 413 (PT.node PT.leaf 2848 413 PT.leaf)) 2850 413 (PT.node (PT.node PT.leaf 2862 416 PT.leaf) 2870 416 PT.leaf)))) 2875 416 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 2877 416 PT.leaf) 2882 417 (PT.node PT.leaf 2884 417 PT.leaf)) 2925 422 (PT.node (PT.node PT.leaf 2964 427 PT.leaf) 2970 428 PT.leaf)) 2976 429 (PT.node (PT.node (PT.node PT.leaf 2988 429 PT.leaf) 3002 431 (PT.node PT.leaf 3016 432 PT.leaf)) 3038 435 (PT.node (PT.node PT.leaf 3052 437 PT.leaf) 3056 437 PT.leaf))) 3058 437 (PT.node (PT.node (PT.node (PT.node PT.leaf 3060 437 PT.leaf) 3105 442 (PT.node PT.leaf 3150 446 PT.leaf)) 3159 446 (PT.node (PT.node PT.leaf 3160 446 PT.leaf) 3192 452 PT.leaf)) 3195 452 (PT.node (PT.node (PT.node PT.leaf 3201 452 PT.leaf) 3206 453 PT.leaf) 3210 454 (PT.node (PT.node PT.leaf 3213 454 PT.leaf) 3264 461 PT.leaf)))))))) 3278 462 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 3288 462 PT.leaf) 3312 465 (PT.node PT.leaf 3324 468 PT.leaf)) 3325 468 (PT.node (PT.node PT.leaf 3332 470 PT.leaf) 3341 470 PT.leaf)) 3346 471 (PT.node (PT.node (PT.node PT.leaf 3348 472 PT.leaf) 3360 473 (PT.node PT.leaf 3375 476 PT.leaf)) 3399 478 (PT.node (PT.node PT.leaf 3408 479 PT.leaf) 3410 479 PT.leaf))) 3422 480 (PT.node (PT.node (PT.node (PT.node PT.leaf 3458 483 PT.leaf) 3480 487 (PT.node PT.leaf 3500 489 PT.leaf)) 3540 495 (PT.node (PT.node PT.leaf 3552 497 PT.leaf) 3556 497 PT.leaf)) 3573 500 (PT.node (PT.node (PT.node PT.leaf 3580 500 PT.leaf) 3591 502 (PT.node PT.leaf 3600 503 PT.leaf)) 3624 507 (PT.node (PT.node PT.leaf 3672 512 PT.leaf) 3674 513 PT.leaf)))) 3690 514 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 3692 515 PT.leaf) 3696 515 (PT.node PT.leaf 3720 519 PT.leaf)) 3724 519 (PT.node (PT.node PT.leaf 3768 524 PT.leaf) 3772 525 PT.leaf)) 3776 525 (PT.node (PT.node (PT.node PT.leaf 3796 527 PT.leaf) 3843 532 (PT.node PT.leaf 3850 533 PT.leaf)) 3864 536 (PT.node (PT.node PT.leaf 3885 538 PT.leaf) 3888 538 PT.leaf))) 3894 539 (PT.node (PT.node (PT.node (PT.node PT.leaf 3900 539 PT.leaf) 3906 539 (PT.node PT.leaf 3927 544 PT.leaf)) 3948 548 (PT.node (PT.node PT.leaf 3951 548 PT.leaf) 4002 551 PT.leaf)) 4020 555 (PT.node (PT.node (PT.node PT.leaf 4026 556 PT.leaf) 4032 557 PT.leaf) 4046 557 (PT.node (PT.node PT.leaf 4048 557 PT.leaf) 4059 560 PT.leaf))))) 4104 565 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 4113 566 PT.leaf) 4114 566 (PT.node PT.leaf 4121 566 PT.leaf)) 4142 570 (PT.node (PT.node PT.leaf 4176 573 PT.leaf) 4185 574 PT.leaf)) 4202 575 (PT.node (PT.node (PT.node PT.leaf 4220 578 PT.leaf) 4239 580 (PT.node PT.leaf 4250 582 PT.leaf)) 4260 584 (PT.node (PT.node PT.leaf 4302 590 PT.leaf) 4303 590 PT.leaf))) 4308 590 (PT.node (PT.node (PT.node (PT.node PT.leaf 4325 590 PT.leaf) 4340 593 (PT.node PT.leaf 4365 596 PT.leaf)) 4367 596 (PT.node (PT.node PT.leaf 4371 596 PT.leaf) 4411 600 PT.leaf)) 4425 602 (PT.node (PT.node (PT.node PT.leaf 4433 602 PT.leaf) 4437 602 (PT.node PT.leaf 4452 605 PT.leaf)) 4459 606 (PT.node (PT.node PT.leaf 4460 606 PT.leaf) 4488 609 PT.leaf)))) 4515 612 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 4532 615 PT.leaf) 4560 617 (PT.node PT.leaf 4564 618 PT.leaf)) 4589 620 (PT.node (PT.node PT.leaf 4592 621 PT.leaf) 4599 622 PT.leaf)) 4608 623 (PT.node (PT.node (PT.node PT.leaf 4641 626 PT.leaf) 4646 627 (PT.node PT.leaf 4648 627 PT.leaf)) 4686 633 (PT.node (PT.node PT.leaf 4704 635 PT.leaf) 4706 635 PT.leaf))) 4708 635 (PT.node (PT.node (PT.node (PT.node PT.leaf 4710 635 PT.leaf) 4712 635 (PT.node PT.leaf 4720 635 PT.leaf)) 4730 638 (PT.node (PT.node PT.leaf 4731 638 PT.leaf) 4750 639 PT.leaf)) 4785 642 (PT.node (PT.node (PT.node PT.leaf 4788 643 PT.leaf) 4790 644 PT.leaf) 4833 650 (PT.node (PT.node PT.leaf 4842 650 PT.leaf) 4843 650 PT.leaf)))))) 4848 650 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 4851 650 PT.leaf) 4858 650 (PT.node PT.leaf 4862 651 PT.leaf)) 4895 654 (PT.node (PT.node PT.leaf 4917 656 PT.leaf) 4920 657 PT.leaf)) 4928 657 (PT.node (PT.node (PT.node PT.leaf 4930 657 PT.leaf) 4932 658 (PT.node PT.leaf 4950 661 PT.leaf)) 4979 666 (PT.node (PT.node PT.leaf 4980 666 PT.leaf) 4998 668 PT.leaf))) 5004 670 (PT.node (PT.node (PT.node (PT.node PT.leaf 5015 672 PT.leaf) 5025 674 (PT.node PT.leaf 5037 674 PT.leaf)) 5060 677 (PT.node (PT.node PT.leaf 5068 677 PT.leaf) 5070 677 PT.leaf)) 5112 683 (PT.node (PT.node (PT.node PT.leaf 5115 684 PT.leaf) 5117 684 (PT.node PT.leaf 5124 685 PT.leaf)) 5130 685 (PT.node (PT.node PT.leaf 5200 692 PT.leaf) 5203 692 PT.leaf)))) 5220 693 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 5232 695 PT.leaf) 5244 697 (PT.node PT.leaf 5263 698 PT.leaf)) 5265 698 (PT.node (PT.node PT.leaf 5270 698 PT.leaf) 5271 698 PT.leaf)) 5292 701 (PT.node (PT.node (PT.node PT.leaf 5324 705 PT.leaf) 5340 706 (PT.node PT.leaf 5357 708 PT.leaf)) 5363 708 (PT.node (PT.node PT.leaf 5388 710 PT.leaf) 5408 713 PT.leaf))) 5415 714 (PT.node (PT.node (PT.node (PT.node PT.leaf 5432 717 PT.leaf) 5434 717 (PT.node PT.leaf 5478 723 PT.leaf)) 5488 725 (PT.node (PT.node PT.leaf 5496 725 PT.leaf) 5532 732 PT.leaf)) 5543 732 (PT.node (PT.node (PT.node PT.leaf 5556 732 PT.leaf) 5565 734 PT.leaf) 5572 735 (PT.node (PT.node PT.leaf 5592 738 PT.leaf) 5604 738 PT.leaf))))) 5658 745 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 5715 752 PT.leaf) 5720 753 (PT.node PT.leaf 5742 755 PT.leaf)) 5772 757 (PT.node (PT.node PT.leaf 5780 758 PT.leaf) 5796 760 PT.leaf)) 5814 763 (PT.node (PT.node (PT.node PT.leaf 5838 765 PT.leaf) 5848 767 (PT.node PT.leaf 5856 769 PT.leaf)) 5859 770 (PT.node (PT.node PT.leaf 5902 776 PT.leaf) 5910 777 PT.leaf))) 5943 780 (PT.node (PT.node (PT.node (PT.node PT.leaf 5976 781 PT.leaf) 6000 783 (PT.node PT.leaf 6030 786 PT.leaf)) 6090 794 (PT.node (PT.node PT.leaf 6120 797 PT.leaf) 6137 800 PT.leaf)) 6156 802 (PT.node (PT.node (PT.node PT.leaf 6182 804 PT.leaf) 6202 806 (PT.node PT.leaf 6213 808 PT.leaf)) 6240 811 (PT.node (PT.node PT.leaf 6258 813 PT.leaf) 6264 814 PT.leaf)))) 6270 815 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 6342 825 PT.leaf) 6345 826 (PT.node PT.leaf 6426 835 PT.leaf)) 6435 836 (PT.node (PT.node PT.leaf 6479 840 PT.leaf) 6656 857 PT.leaf)) 6698 863 (PT.node (PT.node (PT.node PT.leaf 6750 869 PT.leaf) 6768 871 (PT.node PT.leaf 6784 873 PT.leaf)) 6802 875 (PT.node (PT.node PT.leaf 6818 876 PT.leaf) 6834 880 PT.leaf))) 6859 882 (PT.node (PT.node (PT.node (PT.node PT.leaf 6864 883 PT.leaf) 6900 887 (PT.node PT.leaf 6963 894 PT.leaf)) 6975 896 (PT.node (PT.node PT.leaf 7020 903 PT.leaf) 7040 905 PT.leaf)) 7050 906 (PT.node (PT.node (PT.node PT.leaf 7123 912 PT.leaf) 7150 914 PT.leaf) 7200 919 (PT.node (PT.node PT.leaf 7220 923 PT.leaf) 7245 926 PT.leaf))))))) 7260 928 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 7290 929 PT.leaf) 7315 932 (PT.node PT.leaf 7334 935 PT.leaf)) 7371 938 (PT.node (PT.node PT.leaf 7383 938 PT.leaf) 7391 938 PT.leaf)) 7434 942 (PT.node (PT.node (PT.node PT.leaf 7452 943 PT.leaf) 7521 952 (PT.node PT.leaf 7524 953 PT.leaf)) 7707 978 (PT.node (PT.node PT.leaf 7710 978 PT.leaf) 7740 981 PT.leaf))) 7758 984 (PT.node (PT.node (PT.node (PT.node PT.leaf 7776 985 PT.leaf) 7790 986 (PT.node PT.leaf 7808 987 PT.leaf)) 7831 990 (PT.node (PT.node PT.leaf 7833 990 PT.leaf) 7856 992 PT.leaf)) 7857 992 (PT.node (PT.node (PT.node PT.leaf 7860 992 PT.leaf) 7866 992 (PT.node PT.leaf 8000 1007 PT.leaf)) 8004 1007 (PT.node (PT.node PT.leaf 8020 1010 PT.leaf) 8029 1010 PT.leaf)))) 8036 1010 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 8070 1014 PT.leaf) 8075 1014 (PT.node PT.leaf 8094 1018 PT.leaf)) 8106 1019 (PT.node (PT.node PT.leaf 8126 1022 PT.leaf) 8127 1022 PT.leaf)) 8136 1022 (PT.node (PT.node (PT.node PT.leaf 8143 1022 PT.leaf) 8150 1023 (PT.node PT.leaf 8172 1026 PT.leaf)) 8265 1036 (PT.node (PT.node PT.leaf 8272 1037 PT.leaf) 8316 1043 PT.leaf))) 8388 1050 (PT.node (PT.node (PT.node (PT.node PT.leaf 8400 1051 PT.leaf) 8432 1055 (PT.node PT.leaf 8466 1058 PT.leaf)) 8494 1059 (PT.node (PT.node PT.leaf 8568 1067 PT.leaf) 8626 1073 PT.leaf)) 8780 1094 (PT.node (PT.node (PT.node PT.leaf 8788 1095 PT.leaf) 8875 1106 PT.leaf) 8888 1107 (PT.node (PT.node PT.leaf 8910 1108 PT.leaf) 8924 1109 PT.leaf))))) 8946 1112 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 8947 1112 PT.leaf) 9000 1117 (PT.node PT.leaf 9006 1118 PT.leaf)) 9108 1129 (PT.node (PT.node PT.leaf 9196 1139 PT.leaf) 9212 1142 PT.leaf)) 9215 1142 (PT.node (PT.node (PT.node PT.leaf 9291 1150 PT.leaf) 9324 1154 (PT.node PT.leaf 9348 1157 PT.leaf)) 9372 1159 (PT.node (PT.node PT.leaf 9408 1163 PT.leaf) 9435 1168 PT.leaf))) 9462 1171 (PT.node (PT.node (PT.node (PT.node PT.leaf 9570 1183 PT.leaf) 9599 1184 (PT.node PT.leaf 9641 1190 PT.leaf)) 9706 1197 (PT.node (PT.node PT.leaf 9780 1205 PT.leaf) 9856 1215 PT.leaf)) 9870 1217 (PT.node (PT.node (PT.node PT.leaf 9880 1218 PT.leaf) 9943 1226 (PT.node PT.leaf 9945 1226 PT.leaf)) 9947 1226 (PT.node (PT.node PT.leaf 9950 1227 PT.leaf) 9964 1227 PT.leaf)))) 9988 1229 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 9990 1229 PT.leaf) 9996 1229 (PT.node PT.leaf 10184 1251 PT.leaf)) 10235 1254 (PT.node (PT.node PT.leaf 10260 1258 PT.leaf) 10290 1262 PT.leaf)) 10296 1262 (PT.node (PT.node (PT.node PT.leaf 10329 1266 PT.leaf) 10332 1267 (PT.node PT.leaf 10370 1272 PT.leaf)) 10373 1272 (PT.node (PT.node PT.leaf 10375 1272 PT.leaf) 10604 1293 PT.leaf))) 10642 1298 (PT.node (PT.node (PT.node (PT.node PT.leaf 10643 1298 PT.leaf) 10875 1322 (PT.node PT.leaf 10920 1327 PT.leaf)) 10972 1331 (PT.node (PT.node PT.leaf 11004 1336 PT.leaf) 11050 1338 PT.leaf)) 11115 1346 (PT.node (PT.node (PT.node PT.leaf 11136 1349 PT.leaf) 11151 1350 PT.leaf) 11184 1355 (PT.node (PT.node PT.leaf 11232 1357 PT.leaf) 11339 1370 PT.leaf)))))) 11376 1373 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 11517 1388 PT.leaf) 11590 1394 (PT.node PT.leaf 11596 1395 PT.leaf)) 11676 1400 (PT.node (PT.node PT.leaf 11750 1409 PT.leaf) 11760 1409 PT.leaf)) 11772 1409 (PT.node (PT.node (PT.node PT.leaf 11788 1412 PT.leaf) 11997 1438 (PT.node PT.leaf 12121 1452 PT.leaf)) 12128 1452 (PT.node (PT.node PT.leaf 12272 1467 PT.leaf) 12288 1469 PT.leaf))) 12375 1476 (PT.node (PT.node (PT.node (PT.node PT.leaf 12462 1487 PT.leaf) 12540 1497 (PT.node PT.leaf 12768 1523 PT.leaf)) 12798 1525 (PT.node (PT.node PT.leaf 13090 1556 PT.leaf) 13294 1578 PT.leaf)) 13427 1592 (PT.node (PT.node (PT.node PT.leaf 13720 1622 PT.leaf) 13857 1636 (PT.node PT.leaf 13959 1648 PT.leaf)) 13995 1650 (PT.node (PT.node PT.leaf 14064 1658 PT.leaf) 14070 1658 PT.leaf)))) 14091 1662 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 14098 1662 PT.leaf) 14152 1665 (PT.node PT.leaf 14326 1680 PT.leaf)) 14626 1711 (PT.node (PT.node PT.leaf 14858 1740 PT.leaf) 14949 1750 PT.leaf)) 14976 1753 (PT.node (PT.node (PT.node PT.leaf 15125 1766 PT.leaf) 15200 1775 (PT.node PT.leaf 15345 1792 PT.leaf)) 15378 1797 (PT.node (PT.node PT.leaf 15400 1799 PT.leaf) 15538 1812 PT.leaf))) 15834 1847 (PT.node (PT.node (PT.node (PT.node PT.leaf 16134 1877 PT.leaf) 16206 1883 (PT.node PT.leaf 16308 1892 PT.leaf)) 16383 1900 (PT.node (PT.node PT.leaf 16531 1914 PT.leaf) 16728 1933 PT.leaf)) 16826 1941 (PT.node (PT.node (PT.node PT.leaf 16929 1952 PT.leaf) 17073 1968 PT.leaf) 17373 1996 (PT.node (PT.node PT.leaf 17458 2007 PT.leaf) 17758 2038 PT.leaf))))) 18058 2069 (PT.node (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 18179 2082 PT.leaf) 18278 2094 (PT.node PT.leaf 18578 2125 PT.leaf)) 18878 2149 (PT.node (PT.node PT.leaf 19178 2174 PT.leaf) 19229 2180 PT.leaf)) 19529 2214 (PT.node (PT.node (PT.node PT.leaf 19710 2231 PT.leaf) 19924 2252 (PT.node PT.leaf 20224 2286 PT.leaf)) 20524 2316 (PT.node (PT.node PT.leaf 20824 2344 PT.leaf) 21120 2373 PT.leaf))) 21420 2405 (PT.node (PT.node (PT.node (PT.node PT.leaf 21624 2429 PT.leaf) 21924 2457 (PT.node PT.leaf 22224 2489 PT.leaf)) 22507 2516 (PT.node (PT.node PT.leaf 22807 2548 PT.leaf) 23107 2580 PT.leaf)) 23407 2607 (PT.node (PT.node (PT.node PT.leaf 23408 2607 PT.leaf) 23450 2610 PT.leaf) 23453 2610 (PT.node (PT.node PT.leaf 23485 2612 PT.leaf) 23785 2645 PT.leaf)))) 23814 2648 (PT.node (PT.node (PT.node (PT.node (PT.node PT.leaf 24114 2685 PT.leaf) 24414 2710 (PT.node PT.leaf 24696 2734 PT.leaf)) 24996 2762 (PT.node (PT.node PT.leaf 25140 2774 PT.leaf) 25440 2804 PT.leaf)) 25740 2833 (PT.node (PT.node (PT.node PT.leaf 26040 2864 PT.leaf) 26340 2894 (PT.node PT.leaf 26523 2912 PT.leaf)) 26823 2942 (PT.node (PT.node PT.leaf 27123 2974 PT.leaf) 27423 2996 PT.leaf))) 27723 3022 (PT.node (PT.node (PT.node (PT.node PT.leaf 28023 3057 PT.leaf) 28323 3085 (PT.node PT.leaf 28623 3116 PT.leaf)) 28923 3148 (PT.node (PT.node PT.leaf 28942 3150 PT.leaf) 28969 3152 PT.leaf)) 29269 3181 (PT.node (PT.node (PT.node PT.leaf 29569 3209 PT.leaf) 29869 3235 PT.leaf) 30169 3263 (PT.node (PT.node PT.leaf 30469 3290 PT.leaf) 30500 3293 PT.leaf)))))))))

set_option maxRecDepth 100000 in
def W : List (ℕ × ℕ) := [
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (2, 3), (2, 3), (0, 0), (5, 8), (0, 0), (2, 4),
  (1, 5), (1, 3), (6, 8), (3, 9), (3, 7), (6, 8), (1, 2), (1, 2), (3, 9), (1, 13), (4, 9), (5, 8),
  (0, 0), (9, 12), (2, 15), (4, 13), (3, 21), (4, 15), (2, 6), (3, 6), (1, 18), (5, 7), (5, 19), (16, 17),
  (6, 12), (5, 8), (2, 17), (9, 11), (29, 37), (0, 0), (2, 8), (7, 13), (2, 5), (1, 3), (3, 14), (7, 15),
  (6, 7), (4, 6), (5, 11), (6, 27), (1, 2), (5, 15), (3, 8), (45, 49), (14, 19), (6, 28), (34, 36), (17, 58),
  (1, 3), (2, 5), (16, 27), (38, 41), (20, 23), (5, 13), (28, 30), (2, 13), (9, 12), (4, 10), (24, 28), (1, 23),
  (6, 27), (12, 21), (21, 37), (4, 9), (5, 6), (3, 11), (5, 16), (11, 15), (28, 30), (6, 10), (7, 18), (11, 13),
  (7, 11), (10, 17), (10, 15), (2, 25), (15, 19), (17, 18), (2, 15), (4, 13), (6, 16), (47, 63), (10, 16), (1, 29),
  (2, 13), (19, 25), (5, 6), (3, 16), (16, 20), (3, 6), (15, 30), (4, 17), (1, 7), (2, 23), (10, 17), (3, 7),
  (2, 18), (8, 38), (1, 11), (22, 35), (15, 17), (1, 2), (25, 26), (24, 25), (6, 13), (3, 25), (2, 7), (22, 28),
  (16, 29), (4, 12), (2, 7), (5, 17), (10, 16), (3, 5), (10, 22), (4, 8), (6, 15), (7, 22), (3, 6), (14, 18),
  (10, 21), (1, 18), (14, 30), (23, 25), (18, 43), (21, 24), (8, 29), (7, 20), (2, 16), (14, 20), (7, 33), (11, 17),
  (14, 15), (5, 14), (5, 26), (10, 13), (5, 13), (4, 22), (4, 9), (2, 4), (3, 4), (3, 8), (3, 24), (4, 34),
  (8, 13), (16, 18), (18, 19), (10, 12), (10, 12), (6, 7), (11, 16), (28, 61), (4, 23), (6, 44), (18, 33), (7, 29),
  (7, 10), (2, 4), (6, 12), (2, 36), (6, 7), (25, 31), (11, 20), (6, 8), (28, 40), (6, 9), (7, 11), (20, 27),
  (1, 17), (1, 4), (5, 12), (21, 22), (8, 18), (1, 6), (10, 21), (14, 22), (9, 14), (14, 17), (6, 25), (5, 41),
  (1, 10), (5, 9), (28, 46), (5, 33), (7, 10), (4, 8), (25, 29), (9, 10), (8, 30), (25, 34), (13, 23), (5, 12),
  (13, 15), (14, 38), (3, 4), (15, 28), (8, 32), (12, 31), (10, 16), (20, 33), (32, 47), (15, 38), (9, 22), (21, 22),
  (2, 12), (6, 8), (14, 24), (21, 23), (1, 10), (9, 11), (16, 26), (1, 20), (9, 10), (3, 7), (2, 10), (26, 36),
  (18, 21), (1, 7), (5, 22), (17, 21), (3, 5), (24, 36), (7, 12), (10, 30), (15, 16), (10, 38), (7, 17), (18, 34),
  (15, 19), (6, 23), (1, 5), (13, 16), (2, 3), (42, 56), (23, 38), (40, 45), (19, 34), (19, 34), (11, 14), (10, 21),
  (5, 8), (2, 8), (3, 14), (37, 39), (26, 48), (13, 30), (1, 2), (31, 36), (15, 27), (2, 24), (3, 11), (3, 9),
  (5, 26), (5, 21), (2, 14), (1, 20), (7, 38), (18, 30), (25, 27), (61, 63), (7, 12), (1, 5), (5, 31), (45, 55),
  (4, 19), (12, 19), (11, 21), (12, 15), (1, 6), (1, 22), (5, 24), (3, 21), (12, 13), (5, 36), (9, 20), (10, 28),
  (1, 9), (8, 20), (17, 18), (11, 27), (8, 13), (48, 68), (4, 40), (15, 17), (2, 5), (47, 57), (4, 21), (2, 6),
  (2, 23), (15, 17), (12, 21), (6, 16), (50, 77), (34, 38), (10, 21), (4, 5), (12, 16), (4, 11), (11, 12), (31, 45),
  (22, 35), (33, 34), (7, 15), (7, 10), (5, 7), (13, 71), (2, 14), (3, 15), (5, 6), (10, 23), (2, 7), (4, 19),
  (6, 23), (16, 22), (25, 30), (19, 23), (7, 14), (12, 28), (7, 29), (13, 29), (8, 14), (6, 8), (7, 11), (18, 42),
  (12, 14), (1, 8), (15, 26), (6, 24), (3, 9), (13, 15), (15, 17), (13, 29), (3, 7), (2, 9), (2, 5), (7, 14),
  (3, 23), (7, 33), (10, 11), (15, 21), (3, 60), (8, 13), (4, 11), (12, 25), (5, 8), (13, 14), (19, 47), (5, 12),
  (10, 25), (15, 19), (13, 14), (2, 5), (2, 6), (1, 7), (14, 16), (21, 29), (7, 11), (10, 11), (2, 27), (38, 49),
  (1, 5), (6, 21), (5, 12), (1, 29), (6, 22), (8, 38), (14, 17), (4, 32), (19, 33), (15, 43), (8, 11), (6, 13),
  (5, 12), (19, 34), (19, 21), (21, 31), (2, 14), (19, 23), (10, 13), (31, 34), (14, 24), (20, 28), (15, 17), (2, 8),
  (19, 21), (9, 11), (14, 25), (8, 9), (5, 20), (11, 20), (3, 31), (7, 11), (3, 22), (13, 22), (39, 43), (4, 6),
  (15, 21), (3, 4), (3, 12), (3, 12), (7, 11), (18, 27), (6, 22), (12, 25), (3, 13), (12, 28), (13, 15), (17, 60),
  (20, 28), (28, 63), (23, 26), (6, 15), (16, 51), (10, 26), (12, 22), (33, 55), (2, 11), (1, 24), (4, 18), (3, 18),
  (5, 6), (2, 5), (7, 10), (14, 19), (12, 27), (18, 34), (37, 45), (9, 20), (13, 35), (54, 56), (6, 11), (5, 14),
  (3, 13), (11, 23), (6, 26), (11, 31), (5, 22), (6, 12), (8, 16), (9, 23), (5, 6), (33, 36), (19, 22), (3, 6),
  (9, 28), (9, 34), (7, 12), (3, 8), (11, 15), (4, 12), (2, 3), (12, 29), (9, 24), (15, 33), (24, 33), (6, 12),
  (24, 32), (41, 50), (21, 25), (8, 9), (10, 26), (4, 11), (24, 27), (7, 17), (18, 21), (3, 6), (3, 7), (10, 17),
  (4, 13), (1, 38), (5, 22), (8, 15), (11, 19), (9, 19), (4, 16), (11, 14), (16, 29), (5, 19), (1, 4), (16, 59),
  (21, 34), (9, 23), (5, 7), (2, 6), (2, 6), (4, 18), (12, 19), (47, 58), (12, 61)]

def goodK (n k : ℕ) : Bool :=
  match T.find (k * n) with
  | some v => fp (n ^ 2 - v)
  | none => false

def isExc (n : ℕ) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4 || n == 8 || n == 10 || n == 24 || n == 41

def allOK : ℕ → List (ℕ × ℕ) → Bool
  | n, [] => decide (500 < n)
  | n, w :: rest =>
    (isExc n || (decide (1 ≤ w.1) && decide (w.1 < w.2) && decide (w.2 < n) &&
      goodK n w.1 && goodK n w.2)) && allOK (n+1) rest

theorem allOK_sound : ∀ (L : List (ℕ × ℕ)) (n0 : ℕ), allOK n0 L = true →
    ∀ n, n0 ≤ n → n ≤ 500 → isExc n = true ∨
      ∃ k1 k2, 1 ≤ k1 ∧ k1 < k2 ∧ k2 < n ∧ goodK n k1 = true ∧ goodK n k2 = true := by
  intro L
  induction L with
  | nil =>
    intro n0 h n hn hn5
    simp only [allOK, decide_eq_true_eq] at h
    omega
  | cons w rest ih =>
    intro n0 h n hn hn5
    simp only [allOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hw, hr⟩ := h
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · rcases hw with hw | ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
      · exact Or.inl hw
      · exact Or.inr ⟨w.1, w.2, a1, a2, a3, a4, a5⟩
    · exact ih (n0+1) hr n hlt hn5

theorem cert : T.toL [] = P ∧ allOK 0 W = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem good_sound (n k : ℕ) (hn : n ≤ 500) (h : goodK n k = true) :
    Nat.Prime (n ^ 2 - Nat.primeCounting (k * n)) := by
  unfold goodK at h
  split at h
  · rename_i v hv
    have hmem := PT.find_mem T (k * n) v [] hv
    rw [cert.1] at hmem
    rw [allPts _ hmem]
    have hsq : n ^ 2 ≤ 250000 := by nlinarith
    exact (fp_iff (by omega)).mp h
  · exact absurd h (by simp)

end A238568H1

theorem OMA.solution : OMA.R_OeisA238568_conjecture_2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA238568_conjecture_2_R1_H2_R1.H1
  intro n hn ha
  rcases A238568H1.allOK_sound A238568H1.W 0 A238568H1.cert.2 n (Nat.zero_le n) hn with
    hE | ⟨k1, k2, h1, h12, h2, g1, g2⟩
  · simp only [A238568H1.isExc, Bool.or_eq_true, beq_iff_eq] at hE
    rcases hE with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
    all_goals simp
  · have := A238568H1.two_le n k1 k2 h1 h12 h2 (A238568H1.good_sound n k1 hn g1)
      (A238568H1.good_sound n k2 hn g2)
    omega

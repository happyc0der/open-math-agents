import OMAReductions.R_Green14_W_3_15_R3
import Mathlib

-- Step Green14.W_3_15.R3.H3: hypothesis H3 of reduction Green14.W_3_15.R3
-- Credit: @happyc0der
-- H3 := ∃ c : Icc (1 : ℕ) 217 → Fin 2,     (¬ ∃ s : Finset (Icc 1 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧       ∀ x ∈ s, c x = 0) ∧     (¬ ∃ s : Finset (Icc 1 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength 15 ∧       ∀ x ∈ s, c x = 1)
-- Source: certificate pattern adapted from proofs/Green14.W_3_16.R3.H3.lean (Credit: @para1lel),
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R3.H3.lean
-- Witness: the 217-position partition of Tanbir Ahmed (Integers 9 (2009), Table 1), as the
-- bitmask used in lower_witness of
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green14.W_3_15.R1.lean

/-
Proof of hypothesis H3 of Green14.W_3_15.R3: a 2-colouring of the integers 1..217 with no
3-term arithmetic progression of colour 0 and no 15-term arithmetic progression of colour 1.

Position x gets colour 0 exactly when bit x-1 of the witness mask is set. Any k-term
progression (k at least 2) inside 1..217 is extracted to an explicit zero-based start a and
a positive step d with a + (k-1) d < 217. Two Boolean checkers, evaluated by the kernel,
show that no colour-0 3-term progression (1 <= d <= 108) and no colour-1 15-term
progression (1 <= d <= 15) exists.
-/

namespace OMA.G14W315R3H3

open Set

private def witnessMask : ℕ :=
  0x4030018020800d05080200404030008840401802100106202200

private def bitAt (i : ℕ) : Bool :=
  witnessMask.testBit i

private def colOf (i : ℕ) : Fin 2 :=
  if bitAt i then 0 else 1

private def hasBitInAP (a d : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => bitAt (a + t * d) || hasBitInAP a d t

private lemma hasBitInAP_sound {a d k : ℕ} (h : hasBitInAP a d k = true) :
    ∃ t < k, bitAt (a + t * d) = true := by
  induction k with
  | zero => simp [hasBitInAP] at h
  | succ k ih =>
    simp only [hasBitInAP, Bool.or_eq_true] at h
    rcases h with hbit | hrec
    · exact ⟨k, Nat.lt_succ_self k, hbit⟩
    · obtain ⟨t, ht, hbit⟩ := ih hrec
      exact ⟨t, Nat.lt_succ_of_lt ht, hbit⟩

private def checkRedA (d : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    (if a + 2 * d < 217 then !(bitAt a && bitAt (a + d) && bitAt (a + 2 * d)) else true) &&
      checkRedA d a

private def checkRedD : ℕ → Bool
  | 0 => true
  | d + 1 => checkRedA (d + 1) 217 && checkRedD d

private def checkBlueA (d : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    (if a + 14 * d < 217 then hasBitInAP a d 15 else true) &&
      checkBlueA d a

private def checkBlueD : ℕ → Bool
  | 0 => true
  | d + 1 => checkBlueA (d + 1) 217 && checkBlueD d

private lemma checkRedA_sound {d n a : ℕ} (h : checkRedA d n = true) (ha : a < n)
    (hb : a + 2 * d < 217) :
    ¬ (bitAt a = true ∧ bitAt (a + d) = true ∧ bitAt (a + 2 * d) = true) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkRedA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact ih h.2 hlt
    · have h1 := h.1
      rw [if_pos hb] at h1
      intro ⟨h0, h1', h2'⟩
      rw [h0, h1', h2'] at h1
      exact Bool.false_ne_true h1

private lemma checkRedD_sound {D a d : ℕ} (h : checkRedD D = true) (hd0 : 0 < d) (hdD : d ≤ D)
    (ha : a < 217) (hb : a + 2 * d < 217) :
    ¬ (bitAt a = true ∧ bitAt (a + d) = true ∧ bitAt (a + 2 * d) = true) := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [checkRedD, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hdD with rfl | hlt
    · exact checkRedA_sound h.1 ha hb
    · exact ih h.2 (by omega)

private lemma checkBlueA_sound {d n a : ℕ} (h : checkBlueA d n = true) (ha : a < n)
    (hb : a + 14 * d < 217) : ∃ t < 15, bitAt (a + t * d) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkBlueA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact ih h.2 hlt
    · have h1 := h.1
      rw [if_pos hb] at h1
      exact hasBitInAP_sound h1

private lemma checkBlueD_sound {D a d : ℕ} (h : checkBlueD D = true) (hd0 : 0 < d) (hdD : d ≤ D)
    (ha : a < 217) (hb : a + 14 * d < 217) : ∃ t < 15, bitAt (a + t * d) = true := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [checkBlueD, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hdD with rfl | hlt
    · exact checkBlueA_sound h.1 ha hb
    · exact ih h.2 (by omega)

private lemma red_ok : checkRedD 108 = true := by decide +kernel
private lemma blue_ok : checkBlueD 15 = true := by decide +kernel

private lemma extract_ap {k : ℕ} (hk : 2 ≤ k) (col : Fin 2)
    (h : ∃ s : Finset (Icc (1 : ℕ) 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, colOf (x.val - 1) = col) :
    ∃ a d : ℕ, 0 < d ∧ a < 217 ∧ a + (k - 1) * d < 217 ∧
      ∀ t < k, colOf (a + t * d) = col := by
  obtain ⟨s, ⟨a, d, hcard, hset⟩, hcol⟩ := h
  have hmem : ∀ t < k, ∃ x ∈ s, (x : ℕ) = a + t * d := by
    intro t ht
    have hz : a + t * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ) := by
      rw [hset]
      exact ⟨t, by exact_mod_cast ht, by simp⟩
    exact hz
  obtain ⟨x0, -, hx0⟩ := hmem 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx0
  obtain ⟨x1, -, hx1⟩ := hmem (k - 1) (by omega)
  have ha1 : 1 ≤ a := hx0 ▸ x0.property.1
  have hend : a + (k - 1) * d ≤ 217 := hx1 ▸ x1.property.2
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hdz : d = 0 := by omega
    have hsing : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hdz, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, hsing]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  refine ⟨a - 1, d, hd_pos, by omega, by omega, ?_⟩
  intro t ht
  obtain ⟨x, hx, hval⟩ := hmem t ht
  have heq : a - 1 + t * d = x.val - 1 := by omega
  rw [heq]
  exact hcol x hx

private lemma main_proof : OMA.R_Green14_W_3_15_R3.H3 := by
  refine ⟨fun x => colOf (x.val - 1), ?_, ?_⟩
  · intro hred
    obtain ⟨a, d, hd_pos, ha_lt, hbound, hc⟩ := extract_ap (by decide : 2 ≤ 3) 0 hred
    have h0 : bitAt a = true := by
      have h := hc 0 (by decide)
      simp only [Nat.zero_mul, Nat.add_zero, colOf] at h
      cases hb : bitAt a
      · rw [hb] at h; exact absurd h (by decide)
      · rfl
    have h1 : bitAt (a + d) = true := by
      have h := hc 1 (by decide)
      simp only [one_mul, colOf] at h
      cases hb : bitAt (a + d)
      · rw [hb] at h; exact absurd h (by decide)
      · rfl
    have h2 : bitAt (a + 2 * d) = true := by
      have h := hc 2 (by decide)
      simp only [colOf] at h
      cases hb : bitAt (a + 2 * d)
      · rw [hb] at h; exact absurd h (by decide)
      · rfl
    exact checkRedD_sound red_ok hd_pos (by omega) ha_lt hbound ⟨h0, h1, h2⟩
  · intro hblue
    obtain ⟨a, d, hd_pos, ha_lt, hbound, hc⟩ := extract_ap (by decide : 2 ≤ 15) 1 hblue
    obtain ⟨t, ht, hbit⟩ := checkBlueD_sound blue_ok hd_pos (by omega) ha_lt hbound
    have hcol := hc t ht
    simp only [colOf, hbit, ↓reduceIte] at hcol
    exact absurd hcol (by decide)

end OMA.G14W315R3H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R3.H3 := by
  exact OMA.G14W315R3H3.main_proof

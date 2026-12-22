import OMAReductions.R_oeis_a131617_R2

-- Step oeis-a131617.R2.H1: hypothesis H1 of reduction oeis-a131617.R2
-- Credit: @happyc0der
-- H1 := ∀ r a j : ℕ, r ≤ 91 → 0 < a → a < 10 → 91 < r+a*10^j →     5 ∈ Nat.digits 10 (3^(r+a*10^j))

/-!
Leading digit a at position j over a remainder r ≤ 91.
* j ≤ 1: the exponent is at most 181; its power is scanned directly.
* 2 ≤ j ≤ 64: either a five of 3^r at a position p ≤ j survives
  (`A131617LeadingDigit.inherit_position`), or the residue of 3^(r+a*10^j) modulo
  10^141 is computed from 3^(10^j) mod 10^141 (iterated tenth powers) and scanned.
* j ≥ 65: 3^(10^j) = 1 + 10^(j+1)*Y with Y ≡ Z65 (mod 10^65) for one fixed Z65,
  so the digits of 3^(r+a*10^j) at positions j+1 .. j+65 are those of a*3^r*Z65 mod 10^65.
The digit lemmas `linear`, `mem_of_place` and `position_mod` are restated from the
parent reduction file (they are private there). `forceN` and the chunked digit scan
follow the A131617 step proof R1.H2.R2.H1.R1.H1.
-/

namespace A131617Lead

theorem linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨n+z+z*x, by rw [pow_succ,hz]; ring⟩

theorem mem_of_place (x j : ℕ) (h : x/10^j%10=5) : 5 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at h
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    apply List.mem_cons_of_mem _
    apply ih
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h

theorem position_mod (x w i : ℕ) (hi : i < w) :
    (x % 10^w) / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨s,hs⟩ : ∃ s, w=i+(s+1) := ⟨w-i-1,by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  rw [hs,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def fiveAt : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x => x % 10 == 5 || forceN (x / 10) (fiveAt fuel)

theorem fiveAt_sound (fuel x : ℕ) (h : fiveAt fuel x = true) :
    ∃ p < fuel, x / 10^p % 10 = 5 := by
  induction fuel generalizing x with
  | zero => simp [fiveAt] at h
  | succ fuel ih =>
    rw [fiveAt, forceN_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using beq_iff_eq.mp h⟩
    · obtain ⟨p, hp, hd⟩ := ih (x/10) h
      exact ⟨p+1, by omega, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩

/-- Bit i records whether the three-digit block i contains a five. -/
def mask : ℕ := 0x802008020ffc2008020080200802008020ffc2008020080200802008020ffc2008020080200802008020ffc200802008020fffffffffffffffffffffffff0802008020ffc2008020080200802008020ffc2008020080200802008020ffc2008020080200802008020ffc2008020080200802008020ffc200802008020

def hit (r : ℕ) : Bool := ((mask >>> r) % 2 == 1)

theorem hit_table : ∀ i : Fin 1000, hit i.val = true → fiveAt 3 i.val = true := by
  decide +kernel

def inChunks : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, x => hit (x % 1000) || forceN (x / 1000) (inChunks fuel)

theorem inChunks_sound (fuel x : ℕ) (h : inChunks fuel x = true) :
    ∃ p < 3 * fuel, x / 10^p % 10 = 5 := by
  induction fuel generalizing x with
  | zero => simp [inChunks] at h
  | succ fuel ih =>
    rw [inChunks, forceN_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, hp, hd⟩ := fiveAt_sound 3 _ (hit_table ⟨x % 1000, Nat.mod_lt _ (by decide)⟩ h)
      refine ⟨p, by omega, ?_⟩
      have e : (1000 : ℕ) = 10^3 := by norm_num
      simp only [e] at hd
      rwa [position_mod x 3 p hp] at hd
    · obtain ⟨p, hp, hd⟩ := ih (x / 1000) h
      refine ⟨p + 3, by omega, ?_⟩
      rw [Nat.div_div_eq_div_mul] at hd
      rwa [pow_add, Nat.mul_comm, show (10:ℕ)^3 = 1000 by norm_num]

def pw (m : ℕ) : ℕ → ℕ
  | 0 => 3 % m
  | k + 1 => forceN (pw m k) fun t => t^10 % m

theorem pw_succ (m k : ℕ) : pw m (k+1) = (pw m k)^10 % m := by
  rw [pw, forceN_eq]

theorem pw_spec (m k : ℕ) : pw m k = 3^(10^k) % m := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

abbrev M : ℕ := 10^141

def rowA (P : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => forceN (x * P % M) fun y => inChunks 47 y && rowA P n y

theorem rowA_sound (P n x : ℕ) (h : rowA P n x = true) (a : ℕ) (ha : 0 < a) (han : a ≤ n) :
    inChunks 47 (x * P^a % M) = true := by
  induction n generalizing x a with
  | zero => omega
  | succ n ih =>
    rw [rowA, forceN_eq, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a 2 with h1 | h2
    · obtain rfl : a = 1 := by omega
      simpa using h.1
    · have := ih (x * P % M) h.2 (a - 1) (by omega) (by omega)
      rwa [Nat.mod_mul_mod, Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)] at this

def loopJ (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, P => rowA P 9 x && forceN (P^10 % M) (loopJ x n)

theorem loopJ_sound (x n j0 : ℕ) (h : loopJ x n (pw M j0) = true) (j : ℕ) (hj0 : j0 ≤ j)
    (hj : j < j0 + n) : rowA (pw M j) 9 x = true := by
  induction n generalizing j0 with
  | zero => omega
  | succ n ih =>
    rw [loopJ, forceN_eq, Bool.and_eq_true, ← pw_succ] at h
    rcases Nat.eq_or_lt_of_le hj0 with rfl | hlt
    · exact h.1
    · exact ih (j0+1) h.2 (by omega) (by omega)

/-- Lowest position of a five in 3^r, and 65 when 3^r has no five. -/
def pos5 (r : ℕ) : ℕ := ([65, 65, 65, 65, 65, 65, 65, 65, 2, 65, 4, 65, 5, 5, 65, 65, 65, 65, 65, 65, 65, 4, 4, 65, 5, 65, 6, 8, 4, 65, 12, 65, 4, 2, 2, 9, 9, 9, 13, 10, 7, 65, 4, 8, 65, 10, 3, 8, 8, 5, 8, 10, 65, 18, 10, 2, 2, 2, 65, 11, 11, 11, 15, 9, 10, 8, 2, 2, 9, 3, 3, 2, 26, 14, 4, 22, 5, 4, 3, 3, 24, 65, 10, 3, 3, 10, 4, 4, 5, 18, 24, 65] : List ℕ).getD r 65

theorem pos5_spec : ∀ r < 92, pos5 r < 65 → 3^r / 10^(pos5 r) % 10 = 5 := by
  decide +kernel

-- The kernel certificates below run one after another inside this single proof,
-- so only one residue table is held in memory at a time.
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rowOK (r : ℕ) (hr : r < 92) (j : ℕ) (hj : 2 ≤ j) (hjp : j < pos5 r) :
    rowA (pw M j) 9 (3^r) = true := by
  interval_cases r
  · have hb : pos5 0 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^0) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^0) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^0) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 1 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^1) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^1) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^1) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 2 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^2) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^2) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^2) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 3 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^3) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^3) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^3) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 4 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^4) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^4) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^4) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 5 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^5) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^5) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^5) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 6 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^6) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^6) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^6) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 7 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^7) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^7) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^7) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 8 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 9 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^9) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^9) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^9) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 10 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^10) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 11 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^11) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^11) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^11) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 12 = 5 := rfl
    rw [hb] at hjp
    have c : loopJ (3^12) 3 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 3 2 c j hj (by omega)
  · have hb : pos5 13 = 5 := rfl
    rw [hb] at hjp
    have c : loopJ (3^13) 3 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 3 2 c j hj (by omega)
  · have hb : pos5 14 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^14) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^14) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^14) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 15 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^15) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^15) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^15) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 16 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^16) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^16) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^16) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 17 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^17) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^17) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^17) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 18 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^18) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^18) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^18) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 19 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^19) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^19) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^19) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 20 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^20) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^20) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^20) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 21 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^21) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 22 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^22) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 23 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^23) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^23) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^23) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 24 = 5 := rfl
    rw [hb] at hjp
    have c : loopJ (3^24) 3 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 3 2 c j hj (by omega)
  · have hb : pos5 25 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^25) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^25) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^25) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 26 = 6 := rfl
    rw [hb] at hjp
    have c : loopJ (3^26) 4 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 4 2 c j hj (by omega)
  · have hb : pos5 27 = 8 := rfl
    rw [hb] at hjp
    have c : loopJ (3^27) 6 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 6 2 c j hj (by omega)
  · have hb : pos5 28 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^28) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 29 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^29) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^29) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^29) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 30 = 12 := rfl
    rw [hb] at hjp
    have c : loopJ (3^30) 10 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 10 2 c j hj (by omega)
  · have hb : pos5 31 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^31) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^31) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^31) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 32 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^32) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 33 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 34 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 35 = 9 := rfl
    rw [hb] at hjp
    have c : loopJ (3^35) 7 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 7 2 c j hj (by omega)
  · have hb : pos5 36 = 9 := rfl
    rw [hb] at hjp
    have c : loopJ (3^36) 7 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 7 2 c j hj (by omega)
  · have hb : pos5 37 = 9 := rfl
    rw [hb] at hjp
    have c : loopJ (3^37) 7 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 7 2 c j hj (by omega)
  · have hb : pos5 38 = 13 := rfl
    rw [hb] at hjp
    have c : loopJ (3^38) 11 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 11 2 c j hj (by omega)
  · have hb : pos5 39 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^39) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 40 = 7 := rfl
    rw [hb] at hjp
    have c : loopJ (3^40) 5 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 5 2 c j hj (by omega)
  · have hb : pos5 41 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^41) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^41) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^41) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 42 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^42) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 43 = 8 := rfl
    rw [hb] at hjp
    have c : loopJ (3^43) 6 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 6 2 c j hj (by omega)
  · have hb : pos5 44 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^44) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^44) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^44) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 45 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^45) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 46 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^46) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 47 = 8 := rfl
    rw [hb] at hjp
    have c : loopJ (3^47) 6 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 6 2 c j hj (by omega)
  · have hb : pos5 48 = 8 := rfl
    rw [hb] at hjp
    have c : loopJ (3^48) 6 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 6 2 c j hj (by omega)
  · have hb : pos5 49 = 5 := rfl
    rw [hb] at hjp
    have c : loopJ (3^49) 3 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 3 2 c j hj (by omega)
  · have hb : pos5 50 = 8 := rfl
    rw [hb] at hjp
    have c : loopJ (3^50) 6 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 6 2 c j hj (by omega)
  · have hb : pos5 51 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^51) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 52 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^52) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^52) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^52) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 53 = 18 := rfl
    rw [hb] at hjp
    have c : loopJ (3^53) 16 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 16 2 c j hj (by omega)
  · have hb : pos5 54 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^54) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 55 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 56 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 57 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 58 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^58) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^58) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^58) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 59 = 11 := rfl
    rw [hb] at hjp
    have c : loopJ (3^59) 9 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 9 2 c j hj (by omega)
  · have hb : pos5 60 = 11 := rfl
    rw [hb] at hjp
    have c : loopJ (3^60) 9 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 9 2 c j hj (by omega)
  · have hb : pos5 61 = 11 := rfl
    rw [hb] at hjp
    have c : loopJ (3^61) 9 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 9 2 c j hj (by omega)
  · have hb : pos5 62 = 15 := rfl
    rw [hb] at hjp
    have c : loopJ (3^62) 13 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 13 2 c j hj (by omega)
  · have hb : pos5 63 = 9 := rfl
    rw [hb] at hjp
    have c : loopJ (3^63) 7 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 7 2 c j hj (by omega)
  · have hb : pos5 64 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^64) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 65 = 8 := rfl
    rw [hb] at hjp
    have c : loopJ (3^65) 6 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 6 2 c j hj (by omega)
  · have hb : pos5 66 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 67 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 68 = 9 := rfl
    rw [hb] at hjp
    have c : loopJ (3^68) 7 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 7 2 c j hj (by omega)
  · have hb : pos5 69 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^69) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 70 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^70) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 71 = 2 := rfl
    rw [hb] at hjp
    omega
  · have hb : pos5 72 = 26 := rfl
    rw [hb] at hjp
    have c : loopJ (3^72) 24 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 24 2 c j hj (by omega)
  · have hb : pos5 73 = 14 := rfl
    rw [hb] at hjp
    have c : loopJ (3^73) 12 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 12 2 c j hj (by omega)
  · have hb : pos5 74 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^74) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 75 = 22 := rfl
    rw [hb] at hjp
    have c : loopJ (3^75) 20 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 20 2 c j hj (by omega)
  · have hb : pos5 76 = 5 := rfl
    rw [hb] at hjp
    have c : loopJ (3^76) 3 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 3 2 c j hj (by omega)
  · have hb : pos5 77 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^77) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 78 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^78) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 79 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^79) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 80 = 24 := rfl
    rw [hb] at hjp
    have c : loopJ (3^80) 22 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 22 2 c j hj (by omega)
  · have hb : pos5 81 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^81) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^81) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^81) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)
  · have hb : pos5 82 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^82) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 83 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^83) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 84 = 3 := rfl
    rw [hb] at hjp
    have c : loopJ (3^84) 1 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 1 2 c j hj (by omega)
  · have hb : pos5 85 = 10 := rfl
    rw [hb] at hjp
    have c : loopJ (3^85) 8 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 8 2 c j hj (by omega)
  · have hb : pos5 86 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^86) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 87 = 4 := rfl
    rw [hb] at hjp
    have c : loopJ (3^87) 2 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 2 2 c j hj (by omega)
  · have hb : pos5 88 = 5 := rfl
    rw [hb] at hjp
    have c : loopJ (3^88) 3 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 3 2 c j hj (by omega)
  · have hb : pos5 89 = 18 := rfl
    rw [hb] at hjp
    have c : loopJ (3^89) 16 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 16 2 c j hj (by omega)
  · have hb : pos5 90 = 24 := rfl
    rw [hb] at hjp
    have c : loopJ (3^90) 22 (pw M 2) = true := by decide +kernel
    exact loopJ_sound _ 22 2 c j hj (by omega)
  · have hb : pos5 91 = 65 := rfl
    rw [hb] at hjp
    have c0 : loopJ (3^91) 21 (pw M 2) = true := by decide +kernel
    have c1 : loopJ (3^91) 21 (pw M 23) = true := by decide +kernel
    have c2 : loopJ (3^91) 21 (pw M 44) = true := by decide +kernel
    rcases Nat.lt_or_ge j 23 with h0 | h0
    · exact loopJ_sound _ 21 2 c0 j hj (by omega)
    rcases Nat.lt_or_ge j 44 with h1 | h1
    · exact loopJ_sound _ 21 23 c1 j h0 (by omega)
    · exact loopJ_sound _ 21 44 c2 j h1 (by omega)


theorem mid_ok (r a j : ℕ) (hr : r ≤ 91) (ha0 : 0 < a) (ha9 : a < 10) (hj : 2 ≤ j) (hj65 : j < 65) :
    5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  by_cases hp : j < pos5 r
  · have h1 := rowOK r (by omega) j hj hp
    have h2 := rowA_sound _ 9 _ h1 a ha0 (by omega)
    obtain ⟨p, hp', hd⟩ := inChunks_sound 47 _ h2
    have e : 3^r * (pw M j)^a % M = 3^(r+a*10^j) % 10^141 := by
      rw [pw_spec, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, pow_add, Nat.mul_comm a, pow_mul]
    rw [e, position_mod _ 141 p (by omega)] at hd
    exact mem_of_place _ p hd
  · have hlt : pos5 r < 65 := by omega
    exact A131617LeadingDigit.inherit_position r a j (pos5 r) hj (by omega)
      (pos5_spec r (by omega) hlt)

theorem small_tab : ∀ k < 90, inChunks 30 (3^(k+92)) = true := by decide +kernel

theorem small_ok (k : ℕ) (h1 : 91 < k) (h2 : k ≤ 181) : 5 ∈ Nat.digits 10 (3^k) := by
  have := small_tab (k - 92) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  obtain ⟨p, -, hd⟩ := inChunks_sound _ _ this
  exact mem_of_place _ p hd

def Z65 : ℕ := 72716601826712349001982311284857649343931485069328008084427865522

theorem base65 : pw (10^(66+65)) 65 = 1 + 10^66 * Z65 := by decide +kernel

theorem split_mod (N m k c : ℕ) (h : N % 10^(m+k) = 1 + 10^m * c) (hc : c < 10^k) :
    ∃ Y, N = 1 + 10^m * Y ∧ Y % 10^k = c := by
  have hN := Nat.div_add_mod N (10^(m+k))
  generalize N / 10^(m+k) = q at hN
  rw [h] at hN
  refine ⟨c + 10^k * q, ?_, ?_⟩
  · rw [← hN, pow_add]; ring
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem lemmaB (j : ℕ) (hj : 65 ≤ j) :
    ∃ Y, 3^(10^j) = 1 + 10^(j+1) * Y ∧ Y % 10^65 = Z65 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h := pw_spec (10^(66+65)) 65
    rw [base65] at h
    exact split_mod _ 66 65 Z65 h.symm (by decide)
  | succ j hj ih =>
    obtain ⟨Y, hY, hYm⟩ := ih
    obtain ⟨s, hs⟩ := linear (10^(j+1) * Y) 10
    refine ⟨Y + 10^j * Y^2 * s, ?_, ?_⟩
    · rw [pow_succ 10 j, pow_mul, hY, hs]; ring
    · obtain ⟨t, ht⟩ : 10^65 ∣ 10^j := pow_dvd_pow 10 hj
      rw [ht, show 10^65 * t * Y^2 * s = 10^65 * (t * Y^2 * s) by ring,
        Nat.add_mul_mod_self_left, hYm]

def colA (x : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 => inChunks 22 ((a+1) * x % 10^65) && colA x a

def tabFrom (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => colA (3^(s+n) * Z65) 9 && tabFrom s n


theorem colA_sound (x n : ℕ) (h : colA x n = true) (a : ℕ) (ha : 0 < a) (han : a ≤ n) :
    inChunks 22 (a * x % 10^65) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [colA, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a (n+1) with h1 | h1
    · exact ih h.2 (by omega)
    · obtain rfl : a = n + 1 := by omega
      exact h.1

theorem tabFrom_sound (s n : ℕ) (h : tabFrom s n = true) (r : ℕ) (hs : s ≤ r) (hr : r < s + n) :
    colA (3^r * Z65) 9 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tabFrom, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge r (s + n) with h1 | h1
    · exact ih h.2 h1
    · obtain rfl : r = s + n := by omega
      exact h.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem tab_ok (r : ℕ) (hr : r ≤ 91) : colA (3^r * Z65) 9 = true := by
  have tab0 : tabFrom 0 23 = true := by decide +kernel
  have tab1 : tabFrom 23 23 = true := by decide +kernel
  have tab2 : tabFrom 46 23 = true := by decide +kernel
  have tab3 : tabFrom 69 23 = true := by decide +kernel
  rcases Nat.lt_or_ge r 23 with h0 | h0
  · exact tabFrom_sound 0 23 tab0 r (by omega) (by omega)
  rcases Nat.lt_or_ge r 46 with h1 | h1
  · exact tabFrom_sound 23 23 tab1 r h0 (by omega)
  rcases Nat.lt_or_ge r 69 with h2 | h2
  · exact tabFrom_sound 46 23 tab2 r h1 (by omega)
  · exact tabFrom_sound 69 23 tab3 r h2 (by omega)

theorem large_ok (r a j : ℕ) (hr : r ≤ 91) (ha0 : 0 < a) (ha9 : a < 10) (hj : 65 ≤ j) :
    5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  obtain ⟨Y, hY, hYm⟩ := lemmaB j hj
  obtain ⟨z, hz⟩ := linear (10^(j+1) * Y) a
  have hcol := colA_sound _ 9 (tab_ok r hr) a ha0 (by omega)
  obtain ⟨q, hq, hd⟩ := inChunks_sound 22 _ hcol
  have hq65 : q < 65 := by
    by_contra hc
    have hlt : a * (3^r * Z65) % 10^65 < 10^q :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt hlt] at hd
    simp at hd
  obtain ⟨T, hT⟩ : ∃ T, T = a * 3^r * Y + 10^(j+1) * (3^r * Y^2 * z) := ⟨_, rfl⟩
  have hexp : 3^(r+a*10^j) = 3^r + 10^(j+1) * T := by
    rw [pow_add, Nat.mul_comm a, pow_mul, hY, hz, hT]; ring
  have hsmall : 3^r < 10^(j+1) := by
    calc 3^r ≤ 3^91 := Nat.pow_le_pow_right (by norm_num) hr
      _ < 10^44 := by norm_num
      _ ≤ 10^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv : 3^(r+a*10^j) / 10^(j+1) = T := by
    rw [hexp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hsmall, zero_add]
  have hTmod : T % 10^65 = a * (3^r * Z65) % 10^65 := by
    obtain ⟨t, ht⟩ : 10^65 ∣ 10^(j+1) := pow_dvd_pow 10 (by omega)
    have h1 : T = a * 3^r * Y + 10^65 * (t * (3^r * Y^2 * z)) := by rw [hT, ht]; ring
    have h2 := (Nat.mod_modEq Y (10^65)).mul_left (a * 3^r)
    rw [hYm] at h2
    rw [h1, Nat.add_mul_mod_self_left, ← Nat.mul_assoc]
    exact h2.symm
  apply mem_of_place _ (j+1+q)
  rw [pow_add 10 (j+1) q, ← Nat.div_div_eq_div_mul, hdiv, ← position_mod T 65 q hq65, hTmod]
  exact hd

end A131617Lead

theorem OMA.solution : OMA.R_oeis_a131617_R2.H1 := by
  intro r a j hr ha0 ha9 hbig
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hk : r + a * 10^j ≤ 181 := by interval_cases j <;> norm_num <;> omega
    exact A131617Lead.small_ok _ hbig hk
  rcases Nat.lt_or_ge j 65 with hj65 | hj65
  · exact A131617Lead.mid_ok r a j hr ha0 ha9 hj hj65
  · exact A131617Lead.large_ok r a j hr ha0 ha9 hj65

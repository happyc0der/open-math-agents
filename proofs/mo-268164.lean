import OMAStatements.S_mo_268164

-- Problem: Orbifold Vector bundle from parabolic vector bundle
-- Upstream: formal-conjectures statements/mo-268164.lean:0 (declaration OMA.S_mo_268164.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_268164.Pf

open OMA.S_mo_268164

theorem rAddZero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem rMulOne (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem rAddCancel (R : CommRingData) {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have h2 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := by rw [h]
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

theorem rMulZero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, rAddZero]
  exact rAddCancel R h

theorem rNegZero (R : CommRingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [rAddZero] at h
  exact h

theorem lp_ext {R : CommRingData} (f g : LaurentPoly R) (h : ∀ n, lCoeff f n = lCoeff g n) : f = g := by
  revert h
  refine Quotient.inductionOn₂ (s₁ := laurentSetoid R) (s₂ := laurentSetoid R) f g ?_
  intro a b h
  exact Quotient.sound h

@[simp] theorem lCoeff_lZero (R : CommRingData) (n : Int) : lCoeff (lZero R) n = R.zero := rfl

@[simp] theorem lCoeff_lAdd {R : CommRingData} (f g : LaurentPoly R) (n : Int) :
    lCoeff (lAdd f g) n = R.add (lCoeff f n) (lCoeff g n) := by
  refine Quotient.inductionOn₂ (s₁ := laurentSetoid R) (s₂ := laurentSetoid R) f g ?_
  intro a b; rfl

@[simp] theorem lCoeff_lShift {R : CommRingData} (k : Int) (f : LaurentPoly R) (n : Int) :
    lCoeff (lShift k f) n = lCoeff f (n - k) := by
  refine Quotient.inductionOn (s := laurentSetoid R) f ?_
  intro a; rfl

def lMap {R : CommRingData} (φ : Int → R.Carrier → R.Carrier) (hφ : ∀ n, φ n R.zero = R.zero)
    (f : LaurentPoly R) : LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => φ n (a.coeff n), a.lo, a.hi,
       fun n hn => by rw [a.zero_below n hn]; exact hφ n,
       fun n hn => by rw [a.zero_above n hn]; exact hφ n⟩)
    (fun a b (h : ∀ m, a.coeff m = b.coeff m) => Quotient.sound fun n => by
      show φ n (a.coeff n) = φ n (b.coeff n)
      rw [h n])
    f

@[simp] theorem lCoeff_lMap {R : CommRingData} (φ : Int → R.Carrier → R.Carrier)
    (hφ : ∀ n, φ n R.zero = R.zero) (f : LaurentPoly R) (n : Int) :
    lCoeff (lMap φ hφ f) n = φ n (lCoeff f n) := by
  refine Quotient.inductionOn (s := laurentSetoid R) f ?_
  intro a; rfl

def finCoeff {R : CommRingData} (m : Nat) (c : Fin m → R.Carrier) (base : Int) (n : Int) :
    R.Carrier :=
  if h : base ≤ n ∧ n < base + m then c ⟨(n - base).toNat, by omega⟩ else R.zero

def lOfFin {R : CommRingData} (m : Nat) (c : Fin m → R.Carrier) (base : Int) : LaurentPoly R :=
  Quotient.mk (laurentSetoid R)
    ⟨finCoeff m c base, base, base + m,
     fun n hn => by unfold finCoeff; rw [dif_neg (by omega)],
     fun n hn => by unfold finCoeff; rw [dif_neg (by omega)]⟩

@[simp] theorem lCoeff_lOfFin {R : CommRingData} (m : Nat) (c : Fin m → R.Carrier) (base n : Int) :
    lCoeff (lOfFin m c base) n = finCoeff m c base n := rfl

theorem finCoeff_at {R : CommRingData} (m : Nat) (c : Fin m → R.Carrier) (base : Int) (j : Fin m) :
    finCoeff m c base (base + j.val) = c j := by
  unfold finCoeff
  rw [dif_pos (by omega)]
  congr 1
  apply Fin.ext
  simp only
  omega

theorem finCoeff_out {R : CommRingData} (m : Nat) (c : Fin m → R.Carrier) (base n : Int)
    (h : n < base) : finCoeff m c base n = R.zero := by
  unfold finCoeff
  rw [dif_neg (by omega)]

/-! intModFin facts -/

theorem imf_val (N : Nat) (hN : 0 < N) (z : Int) : ((intModFin N hN z).val : Int) = z % (N : Int) := by
  unfold intModFin
  simp only
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

theorem imf_iff (N : Nat) (hN : 0 < N) (z : Int) (i : Fin N) :
    intModFin N hN z = i ↔ ∃ q : Int, z = (i.val : Int) + (N : Int) * q := by
  constructor
  · intro h
    refine ⟨z / (N : Int), ?_⟩
    have h1 := Int.emod_add_mul_ediv z (N : Int)
    have h2 := imf_val N hN z
    rw [h] at h2
    omega
  · intro ⟨q, hq⟩
    apply Fin.ext
    have h2 := imf_val N hN z
    have h3 : z % (N : Int) = (i.val : Int) := by
      rw [hq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

theorem small_mul (N : Nat) (q : Int) (h1 : -(N : Int) < N * q) (h2 : (N : Int) * q < N) : q = 0 := by
  rcases Int.lt_trichotomy q 0 with hq | hq | hq
  · have : (N : Int) * q ≤ N * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact hq
  · have : (N : Int) * 1 ≤ N * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem mul_cases (N : Nat) (q : Int) : q = 0 ∨ (N : Int) ≤ N * q ∨ (N : Int) * q ≤ -(N : Int) := by
  rcases Int.lt_trichotomy q 0 with hq | hq | hq
  · have : (N : Int) * q ≤ N * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    right; right; omega
  · left; exact hq
  · have : (N : Int) * 1 ≤ N * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    right; left; omega

theorem imf_eq_iff (N : Nat) (hN : 0 < N) (a b : Int) :
    intModFin N hN a = intModFin N hN b ↔ ∃ q : Int, a = b + (N : Int) * q := by
  constructor
  · intro h
    obtain ⟨q1, hq1⟩ := (imf_iff N hN a (intModFin N hN b)).1 h
    obtain ⟨q2, hq2⟩ := (imf_iff N hN b (intModFin N hN b)).1 rfl
    refine ⟨q1 - q2, ?_⟩
    rw [Int.mul_sub]
    omega
  · intro ⟨q, hq⟩
    obtain ⟨q2, hq2⟩ := (imf_iff N hN b (intModFin N hN b)).1 rfl
    apply (imf_iff N hN a (intModFin N hN b)).2
    refine ⟨q2 + q, ?_⟩
    rw [Int.mul_add]
    omega

theorem imf_succ (N : Nat) (hN : 0 < N) (n : Int) (i : Fin N) :
    intModFin N hN n = ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ ↔ intModFin N hN (n - 1) = i := by
  rw [imf_iff, imf_iff]
  have hi := i.isLt
  by_cases h : i.val + 1 < N
  · have e : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt h
    simp only [e]
    constructor
    · intro ⟨q, hq⟩; exact ⟨q, by push_cast at hq; omega⟩
    · intro ⟨q, hq⟩; exact ⟨q, by push_cast; omega⟩
  · have e1 : i.val + 1 = N := by omega
    have e : (i.val + 1) % N = 0 := by rw [e1]; exact Nat.mod_self N
    simp only [e]
    constructor
    · intro ⟨q, hq⟩
      refine ⟨q - 1, ?_⟩
      rw [Int.mul_sub]
      omega
    · intro ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      rw [Int.mul_add]
      omega


abbrev Sub2 (R : CommRingData) (m2 : Nat) : Type :=
  { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }

theorem sub2_ext {R : CommRingData} {m2 : Nat} {x y : Sub2 R m2}
    (h1 : ∀ n, lCoeff x.1.1 n = lCoeff y.1.1 n) (h2 : ∀ n, lCoeff x.1.2 n = lCoeff y.1.2 n) :
    x = y :=
  Subtype.ext (Prod.ext (lp_ext _ _ h1) (lp_ext _ _ h2))

theorem inS_add {R : CommRingData} {b : Int} {f g : LaurentPoly R} (hf : InShiftedS b f)
    (hg : InShiftedS b g) : InShiftedS b (lAdd f g) := by
  intro n hn; rw [lCoeff_lAdd, hf n hn, hg n hn, R.zero_add]

theorem inS_map {R : CommRingData} {b : Int} (φ : Int → R.Carrier → R.Carrier)
    (hφ : ∀ n, φ n R.zero = R.zero) {f : LaurentPoly R} (hf : InShiftedS b f) :
    InShiftedS b (lMap φ hφ f) := by
  intro n hn; rw [lCoeff_lMap, hf n hn, hφ n]

theorem inS_shift {R : CommRingData} {b : Int} (k : Int) {f : LaurentPoly R} (hf : InShiftedS b f) :
    InShiftedS (b + k) (lShift k f) := by
  intro n hn; rw [lCoeff_lShift]; exact hf _ (by omega)

theorem inS_mono {R : CommRingData} {b b' : Int} (h : b' ≤ b) {f : LaurentPoly R}
    (hf : InShiftedS b f) : InShiftedS b' f := fun n hn => hf n (by omega)

theorem inS_shift1 {R : CommRingData} {b : Int} {f : LaurentPoly R} (hf : InShiftedS b f) :
    InShiftedS b (lShift 1 f) := inS_mono (by omega) (inS_shift 1 hf)

def filtφ (R : CommRingData) (N : Nat) (hN : 0 < N) (i : Fin N) : Int → R.Carrier → R.Carrier :=
  fun n c => if intModFin N hN n = i then c else R.zero

theorem filtφ_zero (R : CommRingData) (N : Nat) (hN : 0 < N) (i : Fin N) (n : Int) :
    filtφ R N hN i n R.zero = R.zero := by
  unfold filtφ; split <;> rfl

def W2mod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) : GradedSMod R N hN where
  Carrier := Sub2 R m2
  zero := ⟨(lZero R, lZero R), fun _ _ => rfl, fun _ _ => rfl⟩
  add x y := ⟨(lAdd x.1.1 y.1.1, lAdd x.1.2 y.1.2), inS_add x.2.1 y.2.1, inS_add x.2.2 y.2.2⟩
  neg x := ⟨(lMap (fun _ c => R.neg c) (fun _ => rNegZero R) x.1.1,
             lMap (fun _ c => R.neg c) (fun _ => rNegZero R) x.1.2),
            inS_map _ (fun _ => rNegZero R) x.2.1, inS_map _ (fun _ => rNegZero R) x.2.2⟩
  smul a x := ⟨(lMap (fun _ c => R.mul a c) (fun _ => rMulZero R a) x.1.1,
               lMap (fun _ c => R.mul a c) (fun _ => rMulZero R a) x.1.2),
              inS_map _ (fun _ => rMulZero R a) x.2.1, inS_map _ (fun _ => rMulZero R a) x.2.2⟩
  actU x := ⟨(lShift 1 x.1.1, lShift 1 x.1.2), inS_shift1 x.2.1, inS_shift1 x.2.2⟩
  proj i x := ⟨(lMap (filtφ R N hN i) (filtφ_zero R N hN i) x.1.1,
                lMap (filtφ R N hN i) (filtφ_zero R N hN i) x.1.2),
              inS_map _ (filtφ_zero R N hN i) x.2.1, inS_map _ (filtφ_zero R N hN i) x.2.2⟩
  add_assoc := by
    intro x y z; apply sub2_ext <;> intro n <;> simp only [lCoeff_lAdd, R.add_assoc]
  zero_add := by
    intro x; apply sub2_ext <;> intro n <;> simp only [lCoeff_lAdd, lCoeff_lZero, R.zero_add]
  add_comm := by
    intro x y; apply sub2_ext <;> intro n <;> simp only [lCoeff_lAdd] <;> exact R.add_comm _ _
  add_left_neg := by
    intro x; apply sub2_ext <;> intro n <;>
      simp only [lCoeff_lAdd, lCoeff_lMap, lCoeff_lZero, R.add_left_neg]
  smul_add := by
    intro a x y; apply sub2_ext <;> intro n <;> simp only [lCoeff_lAdd, lCoeff_lMap, R.left_distrib]
  smul_one := by
    intro x; apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, R.one_mul]
  smul_mul := by
    intro a b x; apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, R.mul_assoc]
  actU_add := by
    intro x y; apply sub2_ext <;> intro n <;> simp only [lCoeff_lAdd, lCoeff_lShift]
  actU_smul := by
    intro a x; apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, lCoeff_lShift]
  proj_add := by
    intro i x y; apply sub2_ext <;> intro n <;> simp only [lCoeff_lAdd, lCoeff_lMap, filtφ] <;>
      split <;> simp only [R.zero_add]
  proj_smul := by
    intro i a x; apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, filtφ] <;>
      split <;> simp only [rMulZero]
  proj_idem := by
    intro i j x
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, filtφ] <;>
        by_cases hc : intModFin N hN n = i <;> simp only [hc, if_pos, if_false]
    · rw [if_neg hij]
      apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, lCoeff_lZero, filtφ] <;>
        by_cases hc : intModFin N hN n = j
      all_goals first
        | (rw [if_pos hc, if_neg (fun h => hij (h.symm.trans hc))])
        | (rw [if_neg hc])
  proj_actU := by
    intro i x; apply sub2_ext <;> intro n <;> simp only [lCoeff_lMap, lCoeff_lShift, filtφ] <;>
      by_cases h : intModFin N hN (n - 1) = i
    all_goals first
      | (rw [if_pos ((imf_succ N hN n i).2 h), if_pos h])
      | (rw [if_neg (fun h' => h ((imf_succ N hN n i).1 h')), if_neg h])

theorem W2mod_spec (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) :
    IsW2ModWith R N hN m2 (W2mod R N hN m2) rfl :=
  ⟨rfl, fun _ _ => rfl,
   fun c _ n => ⟨lCoeff_lMap _ (fun _ => rMulZero R c) _ n, lCoeff_lMap _ (fun _ => rMulZero R c) _ n⟩,
   fun _ => rfl,
   fun i _ n => ⟨lCoeff_lMap _ (filtφ_zero R N hN i) _ n, lCoeff_lMap _ (filtφ_zero R N hN i) _ n⟩⟩

def Kmod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) : GradedSMod R N hN where
  Carrier := Fin m2 → R.Carrier
  zero := fun _ => R.zero
  add x y := fun j => R.add (x j) (y j)
  neg x := fun j => R.neg (x j)
  smul c x := fun j => R.mul c (x j)
  actU x := fun j => if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero
  proj i x := fun j => if intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then x j else R.zero
  add_assoc := by intro x y z; funext j; exact R.add_assoc _ _ _
  zero_add := by intro x; funext j; exact R.zero_add _
  add_comm := by intro x y; funext j; exact R.add_comm _ _
  add_left_neg := by intro x; funext j; exact R.add_left_neg _
  smul_add := by intro c x y; funext j; exact R.left_distrib _ _ _
  smul_one := by intro x; funext j; exact R.one_mul _
  smul_mul := by intro a b x; funext j; exact R.mul_assoc _ _ _
  actU_add := by
    intro x y; funext j
    by_cases h : 0 < j.val
    · simp only [dif_pos h]
    · simp only [dif_neg h, R.zero_add]
  actU_smul := by
    intro c x; funext j
    by_cases h : 0 < j.val
    · simp only [dif_pos h]
    · simp only [dif_neg h, rMulZero]
  proj_add := by
    intro i x y; funext j
    by_cases h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i
    · simp only [if_pos h]
    · simp only [if_neg h, R.zero_add]
  proj_smul := by
    intro i c x; funext j
    by_cases h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i
    · simp only [if_pos h]
    · simp only [if_neg h, rMulZero]
  proj_idem := by
    intro i i' x
    by_cases hii : i = i'
    · rw [if_pos hii]
      subst hii
      funext j
      by_cases h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i
      · simp only [if_pos h]
      · simp only [if_neg h]
    · rw [if_neg hii]
      funext j
      by_cases h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i'
      · simp only [if_pos h]
        exact if_neg (fun h' : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i =>
          hii (h'.symm.trans h))
      · simp only [if_neg h]
  proj_actU := by
    intro i x; funext j
    by_cases hj : 0 < j.val
    · simp only [dif_pos hj]
      have e : -(N : Int) + s + ((j.val - 1 : Nat) : Int) = (-(N : Int) + s + (j.val : Int)) - 1 := by
        omega
      rw [e]
      by_cases h : intModFin N hN ((-(N : Int) + s + (j.val : Int)) - 1) = i
      · rw [if_pos ((imf_succ N hN _ i).2 h), if_pos h]
      · rw [if_neg (fun h' => h ((imf_succ N hN _ i).1 h')), if_neg h]
    · simp only [dif_neg hj]
      split <;> rfl

theorem Kmod_spec (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    IsKShiftMod R N hN m2 s (Kmod R N hN m2 s) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩


/-! arithmetic helpers -/

theorem mul_le_c (N : Nat) (q c : Int) (h : q ≤ c) : (N : Int) * q ≤ N * c :=
  Int.mul_le_mul_of_nonneg_left h (by omega)

theorem c_le_mul (N : Nat) (q c : Int) (h : c ≤ q) : (N : Int) * c ≤ N * q :=
  Int.mul_le_mul_of_nonneg_left h (by omega)

theorem gam_neg (N : Nat) (hN : 0 < N) (n : Int) (h : n % (N : Int) = 0) (hn : n < 0) :
    n ≤ -(N : Int) := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
  rcases (show q ≤ -1 ∨ 0 ≤ q by omega) with hq1 | hq1
  · have := mul_le_c N q (-1) hq1; omega
  · have := c_le_mul N q 0 hq1; omega

theorem gam_lt (N : Nat) (hN : 0 < N) (n : Int) (h : n % (N : Int) = 0) (hn : n < N) :
    n ≤ 0 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
  rcases (show q ≤ 0 ∨ 1 ≤ q by omega) with hq1 | hq1
  · have := mul_le_c N q 0 hq1; omega
  · have := c_le_mul N q 1 hq1; omega

/-- if `0 < a < 2N` and `a = N q` then `a = N` -/
theorem mul_mid (N : Nat) (q a : Int) (h : a = (N : Int) * q) (h1 : 0 < a) (h2 : a < 2 * (N : Int)) :
    a = N := by
  rcases (show q ≤ 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq1 | hq1 | hq1
  · have := mul_le_c N q 0 hq1; omega
  · subst hq1; omega
  · have := c_le_mul N q 2 hq1; omega

/-- if `0 < a < N` then `a` is not `N q` -/
theorem mul_small (N : Nat) (q a : Int) (h : a = (N : Int) * q) (h1 : 0 < a) (h2 : a < (N : Int)) :
    False := by
  rcases (show q ≤ 0 ∨ 1 ≤ q by omega) with hq1 | hq1
  · have := mul_le_c N q 0 hq1; omega
  · have := c_le_mul N q 1 hq1; omega

/-! Pillar 2 -/

theorem pillar2 : Pillar2BiswasParabolicCorrespondence := by
  intro R N m2 hm0 hmN
  have hN : 0 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro p; constructor
    · rintro ⟨⟨h1, h2⟩, g1, g2⟩
      refine ⟨h1, g1, ?_, g2⟩
      intro n hn
      by_cases hmod : n % (N : Int) = 0
      · exact h2 n (by have := gam_neg N hN n hmod hn; omega)
      · exact g2 n hmod
    · rintro ⟨h1, g1, h2, g2⟩
      exact ⟨⟨h1, inS_mono (by omega) h2⟩, g1, g2⟩
  · intro a p ha1 ha2; constructor
    · rintro ⟨⟨w, ⟨hw1, hw2⟩, rfl⟩, g1, g2⟩
      refine ⟨?_, g1, ?_, g2⟩
      · intro n hn
        by_cases hmod : n % (N : Int) = 0
        · have := gam_lt N hN n hmod hn
          show lCoeff (lShift (a : Int) w.1) n = R.zero
          rw [lCoeff_lShift]; exact hw1 _ (by omega)
        · exact g1 n hmod
      · intro n hn
        by_cases hmod : n % (N : Int) = 0
        · have := gam_neg N hN n hmod hn
          show lCoeff (lShift (a : Int) w.2) n = R.zero
          rw [lCoeff_lShift]; exact hw2 _ (by omega)
        · exact g2 n hmod
    · rintro ⟨h1, g1, h2, g2⟩
      refine ⟨⟨(lShift (-(a : Int)) p.1, lShift (-(a : Int)) p.2), ⟨?_, ?_⟩, ?_⟩, g1, g2⟩
      · intro n hn; rw [lCoeff_lShift]; exact h1 _ (by omega)
      · intro n hn; rw [lCoeff_lShift]; exact h2 _ (by omega)
      · apply Prod.ext <;> apply lp_ext <;> intro n <;> simp only [lCoeff_lShift] <;> congr 1 <;> omega
  · intro a p ha1 ha2; constructor
    · rintro ⟨⟨w, ⟨hw1, hw2⟩, rfl⟩, g1, g2⟩
      refine ⟨?_, g1, ?_, g2⟩
      · intro n hn
        by_cases hmod : n % (N : Int) = 0
        · have := gam_lt N hN n hmod hn
          show lCoeff (lShift (a : Int) w.1) n = R.zero
          rw [lCoeff_lShift]; exact hw1 _ (by omega)
        · exact g1 n hmod
      · intro n hn
        by_cases hmod : n % (N : Int) = 0
        · have := gam_lt N hN n hmod hn
          show lCoeff (lShift (a : Int) w.2) n = R.zero
          rw [lCoeff_lShift]; exact hw2 _ (by omega)
        · exact g2 n hmod
    · rintro ⟨h1, g1, h2, g2⟩
      refine ⟨⟨(lShift (-(a : Int)) p.1, lShift (-(a : Int)) p.2), ⟨?_, ?_⟩, ?_⟩, g1, g2⟩
      · intro n hn; rw [lCoeff_lShift]; exact h1 _ (by omega)
      · intro n hn; rw [lCoeff_lShift]; exact h2 _ (by omega)
      · apply Prod.ext <;> apply lp_ext <;> intro n <;> simp only [lCoeff_lShift] <;> congr 1 <;> omega

/-! The equivariant map `W2 -> K_true` for arbitrary models -/

theorem exists_pi (R : CommRingData) (N m2 : Nat) (hN : 0 < N) (hm0 : 0 < m2) (hmN : m2 < N)
    (W2 : GradedSMod R N hN) (hC : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hC)
    (Ks : GradedSMod R N hN) (hC' : Ks.Carrier = kShiftCarrier R m2)
    (hK : IsKShiftMod R N hN m2 ((N : Int) - (m2 : Int)) Ks) :
    ∃ phi : GradedSHom W2 Ks,
      (∀ x (j : Fin m2), (hC' ▸ phi.toFun x) j = lCoeff (hC ▸ x).val.1 (-(m2 : Int) + (j.val : Int))) ∧
      (∀ y, ∃ x, phi.toFun x = y) := by
  obtain ⟨C, zero, add, neg, smul, actU, proj, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    a13⟩ := W2
  have hC2 : C = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p } := hC
  subst hC2
  obtain ⟨C', zero', add', neg', smul', actU', proj', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13⟩ := Ks
  have hC'2 : C' = (Fin m2 → R.Carrier) := hC'
  subst hC'2
  obtain ⟨hz, ha, hs, hu, hp⟩ := hW2
  obtain ⟨hC'', kz, ka, ks, ku, kp⟩ := hK
  have hz' : zero.val = (lZero R, lZero R) := hz
  have ha' : ∀ x y, (add x y).val = (lAdd x.val.1 y.val.1, lAdd x.val.2 y.val.2) := ha
  have hs' : ∀ c x n, lCoeff (smul c x).val.1 n = R.mul c (lCoeff x.val.1 n) ∧
      lCoeff (smul c x).val.2 n = R.mul c (lCoeff x.val.2 n) := hs
  have hu' : ∀ x, (actU x).val = (lShift 1 x.val.1, lShift 1 x.val.2) := hu
  have hp' : ∀ i x n, lCoeff (proj i x).val.1 n =
      (if intModFin N hN n = i then lCoeff x.val.1 n else R.zero) ∧
      lCoeff (proj i x).val.2 n = (if intModFin N hN n = i then lCoeff x.val.2 n else R.zero) := hp
  have kz' : ∀ j, zero' j = R.zero := kz
  have ka' : ∀ x y j, add' x y j = R.add (x j) (y j) := ka
  have ks' : ∀ c x j, smul' c x j = R.mul c (x j) := ks
  have ku' : ∀ x (j : Fin m2), actU' x j =
      if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero := ku
  have kp' : ∀ i x (j : Fin m2), proj' i x j =
      if intModFin N hN (-(N : Int) + ((N : Int) - (m2 : Int)) + (j.val : Int)) = i then x j
      else R.zero := kp
  refine ⟨⟨fun x j => lCoeff x.val.1 (-(m2 : Int) + j), ?_, ?_, ?_, ?_, ?_⟩, fun x j => rfl, ?_⟩
  · funext j
    show lCoeff zero.val.1 _ = zero' j
    rw [kz', hz']; rfl
  · intro x y; funext j
    show lCoeff (add x y).val.1 _ = add' _ _ j
    rw [ka', ha']; exact lCoeff_lAdd _ _ _
  · intro c x; funext j
    show lCoeff (smul c x).val.1 _ = smul' c _ j
    rw [ks', (hs' c x _).1]
  · intro x; funext j
    show lCoeff (actU x).val.1 _ = actU' _ j
    rw [ku', hu']
    simp only [lCoeff_lShift]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]
      show lCoeff x.val.1 _ = lCoeff x.val.1 _
      congr 1; omega
    · rw [dif_neg hj]
      exact x.2.1 _ (by omega)
  · intro i x; funext j
    show lCoeff (proj i x).val.1 _ = proj' i _ j
    rw [kp', (hp' i x _).1]
    have e : -(N : Int) + ((N : Int) - (m2 : Int)) + (j.val : Int) = -(m2 : Int) + j.val := by omega
    rw [e]
  · intro y
    refine ⟨⟨(lOfFin m2 y (-(m2 : Int)), lZero R), fun n hn => finCoeff_out m2 y _ n hn,
      fun _ _ => rfl⟩, ?_⟩
    funext j
    show lCoeff (lOfFin m2 y (-(m2 : Int))) (-(m2 : Int) + j) = y j
    rw [lCoeff_lOfFin, finCoeff_at]

/-! Vanishing of components of equivariant maps -/

theorem vanish (R : CommRingData) (N m2 : Nat) (hN : 0 < N)
    (W2 : GradedSMod R N hN) (hC : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hC) (s : Int) (Ks : GradedSMod R N hN)
    (hC' : Ks.Carrier = kShiftCarrier R m2) (hK : IsKShiftMod R N hN m2 s Ks)
    (phi : GradedSHom W2 Ks) (k : Nat)
    (hk : ∀ j' : Nat, j' ≤ k →
      intModFin N hN (-(N : Int) + s + (j' : Int)) ≠ intModFin N hN (-(m2 : Int))) :
    ∀ (j : Fin m2), j.val = k → ∀ x : W2.Carrier, (hC' ▸ phi.toFun x) j = R.zero := by
  obtain ⟨C, zero, add, neg, smul, actU, proj, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    a13⟩ := W2
  have hC2 : C = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p } := hC
  subst hC2
  obtain ⟨C', zero', add', neg', smul', actU', proj', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13⟩ := Ks
  have hC'2 : C' = (Fin m2 → R.Carrier) := hC'
  subst hC'2
  obtain ⟨hz, ha, hs, hu, hp⟩ := hW2
  obtain ⟨hC'', kz, ka, ks, ku, kp⟩ := hK
  have hu' : ∀ x, (actU x).val = (lShift 1 x.val.1, lShift 1 x.val.2) := hu
  have hp' : ∀ i x n, lCoeff (proj i x).val.1 n =
      (if intModFin N hN n = i then lCoeff x.val.1 n else R.zero) ∧
      lCoeff (proj i x).val.2 n = (if intModFin N hN n = i then lCoeff x.val.2 n else R.zero) := hp
  have ku' : ∀ x (j : Fin m2), actU' x j =
      if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero := ku
  have kp' : ∀ i x (j : Fin m2), proj' i x j =
      if intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then x j else R.zero := kp
  obtain ⟨f, f0, fadd, fsmul, factU, fproj⟩ := phi
  have factU' : ∀ x, f (actU x) = actU' (f x) := factU
  have fproj' : ∀ i x, f (proj i x) = proj' i (f x) := fproj
  -- one step
  have step : ∀ (j : Fin m2) (x : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }),
      intModFin N hN (-(N : Int) + s + (j.val : Int)) ≠ intModFin N hN (-(m2 : Int)) →
      ∃ x' : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p },
        f x j = if h : 0 < j.val then f x' ⟨j.val - 1, by omega⟩ else R.zero := by
    intro j x hne
    let d := intModFin N hN (-(N : Int) + s + (j.val : Int))
    let z := proj d x
    have hz1 : lCoeff z.val.1 (-(m2 : Int)) = R.zero := by
      rw [(hp' d x _).1, if_neg (fun h => hne h.symm)]
    have hz2 : lCoeff z.val.2 (-(m2 : Int)) = R.zero := by
      rw [(hp' d x _).2, if_neg (fun h => hne h.symm)]
    have hin1 : InShiftedS (-(m2 : Int)) (lShift (-1) z.val.1) := by
      intro n hn
      rw [lCoeff_lShift]
      by_cases hn2 : n - -1 < -(m2 : Int)
      · exact z.2.1 _ hn2
      · have e : n - -1 = -(m2 : Int) := by omega
        rw [e]; exact hz1
    have hin2 : InShiftedS (-(m2 : Int)) (lShift (-1) z.val.2) := by
      intro n hn
      rw [lCoeff_lShift]
      by_cases hn2 : n - -1 < -(m2 : Int)
      · exact z.2.2 _ hn2
      · have e : n - -1 = -(m2 : Int) := by omega
        rw [e]; exact hz2
    let z' : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p } :=
      ⟨(lShift (-1) z.val.1, lShift (-1) z.val.2), hin1, hin2⟩
    have hzz : actU z' = z := by
      apply Subtype.ext
      rw [hu']
      apply Prod.ext <;> apply lp_ext <;> intro n <;> simp only [lCoeff_lShift, z'] <;> congr 1 <;>
        omega
    refine ⟨z', ?_⟩
    have e1 : f x j = proj' d (f x) j := by
      rw [kp', if_pos rfl]
    rw [e1, ← fproj']
    show f z j = _
    rw [← hzz, factU', ku']
  intro j hj x
  show f x j = R.zero
  induction k generalizing j x with
  | zero =>
    obtain ⟨x', hx'⟩ := step j x (hk 0 (Nat.le_refl 0) ∘ (by rw [hj]; exact id))
    rw [hx', dif_neg (by omega)]
  | succ k ih =>
    obtain ⟨x', hx'⟩ := step j x (by rw [hj]; exact hk (k + 1) (Nat.le_refl _))
    rw [hx', dif_pos (by omega)]
    exact ih (fun j' hj' => hk j' (by omega)) ⟨j.val - 1, by omega⟩ (by simp only; omega) x'


/-! Pillar 3 -/

theorem no_surj (R : CommRingData) (N m2 : Nat) (hN : 0 < N) (hm0 : 0 < m2)
    (W2 : GradedSMod R N hN) (hC : W2.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (hW2 : IsW2ModWith R N hN m2 W2 hC) (s : Int) (Ks : GradedSMod R N hN)
    (hK : IsKShiftMod R N hN m2 s Ks)
    (h0 : intModFin N hN (-(N : Int) + s + ((0 : Nat) : Int)) ≠ intModFin N hN (-(m2 : Int)))
    (phi : GradedSHom W2 Ks) : ¬ (∀ y : Ks.Carrier, ∃ x : W2.Carrier, phi.toFun x = y) := by
  intro hsurj
  obtain ⟨hC', hspec⟩ := hK
  have hv := vanish R N m2 hN W2 hC hW2 s Ks hC' ⟨hC', hspec⟩ phi 0
    (fun j' hj' => by
      have e : j' = 0 := by omega
      subst e; exact h0) ⟨0, hm0⟩ rfl
  obtain ⟨C', zero', add', neg', smul', actU', proj', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13⟩ := Ks
  have hC'2 : C' = (Fin m2 → R.Carrier) := hC'
  subst hC'2
  obtain ⟨x, hx⟩ := hsurj (fun j => if j.val = 0 then R.one else R.zero)
  have hv' : phi.toFun x ⟨0, hm0⟩ = R.zero := hv x
  rw [hx] at hv'
  exact R.one_ne_zero hv'

theorem pillar3 : Pillar3EquivariantObstructionToK1 := by
  intro R N m2 hN hm0 hmN W2 hC hW2
  refine ⟨fun s Ks hsN hK => ⟨fun ⟨phi, hsurj⟩ => ?_, fun hs => ?_⟩, fun K1 hK1 phi => ?_,
    fun h2m K1 hK1 phi x => ?_⟩
  · rcases Nat.decEq s (N - m2) with hne | heq
    · exfalso
      refine no_surj R N m2 hN hm0 W2 hC hW2 (s : Int) Ks hK ?_ phi hsurj
      intro h
      obtain ⟨q, hq⟩ := (imf_eq_iff N hN _ _).1 h
      have := mul_mid N (q + 1) ((s : Int) + m2) (by rw [Int.mul_add]; omega) (by omega) (by omega)
      omega
    · exact heq
  · have hs' : ((s : Nat) : Int) = (N : Int) - (m2 : Int) := by omega
    rw [hs'] at hK
    obtain ⟨hC', hspec⟩ := hK
    obtain ⟨phi, _, hsurj⟩ := exists_pi R N m2 hN hm0 hmN W2 hC hW2 Ks hC' ⟨hC', hspec⟩
    exact ⟨phi, hsurj⟩
  · refine no_surj R N m2 hN hm0 W2 hC hW2 0 K1 hK1 ?_ phi
    intro h
    obtain ⟨q, hq⟩ := (imf_eq_iff N hN _ _).1 h
    exact mul_small N (q + 1) (m2 : Int) (by rw [Int.mul_add]; omega) (by omega) (by omega)
  · have hcond : ∀ j' : Nat, j' < m2 →
        intModFin N hN (-(N : Int) + 0 + (j' : Int)) ≠ intModFin N hN (-(m2 : Int)) := by
      intro j' hj' h
      obtain ⟨q, hq⟩ := (imf_eq_iff N hN _ _).1 h
      exact mul_small N (q + 1) ((j' : Int) + m2) (by rw [Int.mul_add]; omega) (by omega)
        (by omega)
    obtain ⟨hC', hspec⟩ := hK1
    have hv : ∀ j : Fin m2, (hC' ▸ phi.toFun x) j = R.zero := fun j =>
      vanish R N m2 hN W2 hC hW2 0 K1 hC' ⟨hC', hspec⟩ phi j.val
        (fun j' hj' => hcond j' (by omega)) j rfl x
    obtain ⟨kz, -⟩ := hspec
    obtain ⟨C', zero', add', neg', smul', actU', proj', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
      b12, b13⟩ := K1
    have hC'2 : C' = (Fin m2 → R.Carrier) := hC'
    subst hC'2
    have kz' : ∀ j, zero' j = R.zero := kz
    have hv' : ∀ j, phi.toFun x j = R.zero := hv
    funext j
    exact (hv' j).trans (kz' j).symm

/-! generic sums and powers -/

theorem ev_sum {R : CommRingData} {N : Nat} {hN : 0 < N} (M : GradedSMod R N hN)
    (ev : M.Carrier → R.Carrier) (hadd : ∀ a b, ev (M.add a b) = R.add (ev a) (ev b))
    (hzero : ev M.zero = R.zero) (F : Nat → M.Carrier) (v : R.Carrier) (i0 : Nat)
    (hF : ∀ i, i ≠ i0 → ev (F i) = R.zero) (hF0 : ev (F i0) = v) :
    ∀ n, ev (modFinSum M n (fun i => F i.val)) = if i0 < n then v else R.zero := by
  intro n
  induction n with
  | zero =>
    show ev M.zero = _
    rw [hzero, if_neg (by omega)]
  | succ n ih =>
    show ev (M.add (modFinSum M n (fun i => F i.val)) (F n)) = _
    rw [hadd, ih]
    by_cases h1 : i0 < n
    · rw [if_pos h1, if_pos (by omega), hF n (by omega), rAddZero]
    · by_cases h2 : i0 = n
      · subst h2
        rw [if_neg h1, if_pos (by omega), hF0, R.zero_add]
      · rw [if_neg h1, if_neg (by omega), hF n (fun h => h2 h.symm), R.zero_add]

theorem pow_formula {R : CommRingData} {N : Nat} {hN : 0 < N} (m2 : Nat) (M : GradedSMod R N hN)
    (toF : M.Carrier → Fin m2 → R.Carrier)
    (hu : ∀ x (j : Fin m2), toF (M.actU x) j =
      if h : 0 < j.val then toF x ⟨j.val - 1, by omega⟩ else R.zero) :
    ∀ k x (j : Fin m2), toF (actUPow M k x) j =
      if h : k ≤ j.val then toF x ⟨j.val - k, by omega⟩ else R.zero := by
  intro k
  induction k with
  | zero =>
    intro x j
    rw [dif_pos (Nat.zero_le _)]
    rfl
  | succ k ih =>
    intro x j
    show toF (M.actU (actUPow M k x)) j = _
    rw [hu]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj, ih]
      by_cases hk : k ≤ j.val - 1
      · rw [dif_pos hk, dif_pos (by omega)]
        congr 1
        apply Fin.ext
        simp only
        omega
      · rw [dif_neg hk, dif_neg (by omega)]
    · rw [dif_neg hj, dif_neg (by omega)]

/-! Pillar 4 -/

theorem pillar4 : Pillar4QuotientLengthSupportAndDeterminant := by
  intro R N m2 hN hm0 hmN Ktrue hK
  obtain ⟨hC', kz, ka, ks, ku, kp⟩ := hK
  obtain ⟨C', zero', add', neg', smul', actU', proj', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13⟩ := Ktrue
  have hC'2 : C' = (Fin m2 → R.Carrier) := hC'
  subst hC'2
  let K : GradedSMod R N hN := ⟨Fin m2 → R.Carrier, zero', add', neg', smul', actU', proj', b1, b2,
    b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  have kz' : ∀ j, zero' j = R.zero := kz
  have ka' : ∀ x y j, add' x y j = R.add (x j) (y j) := ka
  have ks' : ∀ c x j, smul' c x j = R.mul c (x j) := ks
  have ku' : ∀ x (j : Fin m2), actU' x j =
      if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero := ku
  have hpow := pow_formula m2 K (fun x => x) ku'
  let basis : Fin m2 → (Fin m2 → R.Carrier) := fun j k => if k = j then R.one else R.zero
  have key : ∀ c : Fin m2 → R.Carrier,
      modFinSum K m2 (fun i => smul' (c i) (basis i)) = c := by
    intro c
    funext k
    let F : Nat → (Fin m2 → R.Carrier) := fun i =>
      if h : i < m2 then smul' (c ⟨i, h⟩) (basis ⟨i, h⟩) else zero'
    have e : (fun i : Fin m2 => smul' (c i) (basis i)) = (fun i : Fin m2 => F i.val) := by
      funext i; simp only [F, dif_pos i.isLt]
    rw [e]
    have h := ev_sum K (fun y => y k) (fun a b => ka' a b k) (kz' k) F (c k) k.val ?_ ?_ m2
    · rw [if_pos k.isLt] at h; exact h
    · intro i hi
      show F i k = R.zero
      simp only [F]
      split
      · rename_i hlt
        rw [ks']
        show R.mul (c ⟨i, hlt⟩) (if k = ⟨i, hlt⟩ then R.one else R.zero) = R.zero
        rw [if_neg (fun h' => hi (by rw [h']))]
        exact rMulZero R _
      · exact kz' k
    · show F k.val k = c k
      simp only [F, dif_pos k.isLt]
      rw [ks']
      show R.mul (c ⟨k.val, k.isLt⟩) (if k = ⟨k.val, k.isLt⟩ then R.one else R.zero) = c k
      rw [if_pos rfl]
      exact rMulOne R _
  refine ⟨⟨basis, fun x j => x j, fun x => key x, fun c j => ?_⟩, ?_, ?_, ?_⟩
  · show (modFinSum K m2 (fun i => smul' (c i) (basis i))) j = c j
    rw [key c]
  · intro x
    funext j
    have h1 := hpow m2 x j
    rw [dif_neg (by omega)] at h1
    exact h1.trans (kz' j).symm
  · refine ⟨fun j => if j.val = 0 then R.one else R.zero, fun h => ?_⟩
    have h1 := hpow (m2 - 1) (fun j => if j.val = 0 then R.one else R.zero) ⟨m2 - 1, by omega⟩
    rw [dif_pos (Nat.le_refl _)] at h1
    have h2 := congrFun h ⟨m2 - 1, by omega⟩
    have h3 := h1.symm.trans (h2.trans (kz' _))
    simp at h3
    exact R.one_ne_zero h3
  · intro f1 f2
    constructor
    · intro hf
      refine ⟨lShift (-(m2 : Int)) f1, f2, ⟨?_, hf.2⟩, ?_, rfl⟩
      · intro n hn; rw [lCoeff_lShift]; exact hf.1 _ (by omega)
      · apply lp_ext; intro n; rw [lCoeff_lShift, lCoeff_lShift]; congr 1; omega
    · rintro ⟨g1, g2, hg, rfl, rfl⟩
      refine ⟨?_, hg.2⟩
      intro n hn
      rw [lCoeff_lShift]; exact hg.1 _ (by omega)

/-! Pillar 1 -/

theorem W2_proj_c1 (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (i : Fin N)
    (x : Sub2 R m2) (n : Int) :
    lCoeff ((W2mod R N hN m2).proj i x).1.1 n =
      if intModFin N hN n = i then lCoeff x.1.1 n else R.zero :=
  lCoeff_lMap _ (filtφ_zero R N hN i) _ n

theorem W2_proj_c2 (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (i : Fin N)
    (x : Sub2 R m2) (n : Int) :
    lCoeff ((W2mod R N hN m2).proj i x).1.2 n =
      if intModFin N hN n = i then lCoeff x.1.2 n else R.zero :=
  lCoeff_lMap _ (filtφ_zero R N hN i) _ n

theorem ev_sumF {R : CommRingData} {N : Nat} {hN : 0 < N} (M : GradedSMod R N hN)
    (ev : M.Carrier → R.Carrier) (hadd : ∀ a b, ev (M.add a b) = R.add (ev a) (ev b))
    (hzero : ev M.zero = R.zero) (v : R.Carrier) (i0 : Nat) :
    ∀ n (G : Fin n → M.Carrier), (∀ i : Fin n, i.val ≠ i0 → ev (G i) = R.zero) →
      (∀ h : i0 < n, ev (G ⟨i0, h⟩) = v) →
      ev (modFinSum M n G) = if i0 < n then v else R.zero := by
  intro n
  induction n with
  | zero =>
    intro G _ _
    show ev M.zero = _
    rw [hzero, if_neg (by omega)]
  | succ n ih =>
    intro G hG hG0
    show ev (M.add (modFinSum M n (fun i => G ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (G ⟨n, Nat.lt_succ_self n⟩)) = _
    rw [hadd, ih (fun i => G ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => hG _ hi)
      (fun h => hG0 (by omega))]
    by_cases h1 : i0 < n
    · rw [if_pos h1, if_pos (by omega), hG ⟨n, Nat.lt_succ_self n⟩ (by simp only; omega), rAddZero]
    · by_cases h2 : i0 = n
      · subst h2
        rw [if_neg h1, if_pos (by omega), hG0 (by omega), R.zero_add]
      · rw [if_neg h1, if_neg (by omega), hG ⟨n, Nat.lt_succ_self n⟩ (by simp only; omega),
          R.zero_add]

theorem W2_decomp (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) :
    IsGradedDecomposed (W2mod R N hN m2) := by
  intro x
  apply sub2_ext
  · intro n
    have h := ev_sumF (W2mod R N hN m2) (fun y => lCoeff y.1.1 n) (fun a b => lCoeff_lAdd _ _ _) rfl
      (lCoeff x.1.1 n) (intModFin N hN n).val N (fun i => (W2mod R N hN m2).proj i x) ?_ ?_
    · rw [if_pos (Fin.isLt _)] at h; exact h
    · intro i hi
      show lCoeff ((W2mod R N hN m2).proj i x).1.1 n = R.zero
      exact (W2_proj_c1 R N hN m2 i x n).trans (if_neg (fun h' => hi (by rw [h'])))
    · intro h
      show lCoeff ((W2mod R N hN m2).proj ⟨(intModFin N hN n).val, h⟩ x).1.1 n = lCoeff x.1.1 n
      exact (W2_proj_c1 R N hN m2 _ x n).trans (if_pos (Fin.ext rfl))
  · intro n
    have h := ev_sumF (W2mod R N hN m2) (fun y => lCoeff y.1.2 n) (fun a b => lCoeff_lAdd _ _ _) rfl
      (lCoeff x.1.2 n) (intModFin N hN n).val N (fun i => (W2mod R N hN m2).proj i x) ?_ ?_
    · rw [if_pos (Fin.isLt _)] at h; exact h
    · intro i hi
      show lCoeff ((W2mod R N hN m2).proj i x).1.2 n = R.zero
      exact (W2_proj_c2 R N hN m2 i x n).trans (if_neg (fun h' => hi (by rw [h'])))
    · intro h
      show lCoeff ((W2mod R N hN m2).proj ⟨(intModFin N hN n).val, h⟩ x).1.2 n = lCoeff x.1.2 n
      exact (W2_proj_c2 R N hN m2 _ x n).trans (if_pos (Fin.ext rfl))

theorem K_decomp (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    IsGradedDecomposed (Kmod R N hN m2 s) := by
  intro x
  funext j
  have h := ev_sumF (Kmod R N hN m2 s) (fun y => y j) (fun a b => rfl) rfl (x j)
    (intModFin N hN (-(N : Int) + s + (j.val : Int))).val N (fun i => (Kmod R N hN m2 s).proj i x)
    ?_ ?_
  · rw [if_pos (Fin.isLt _)] at h; exact h
  · intro i hi
    show (if intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then x j else R.zero) = R.zero
    rw [if_neg (fun h' => hi (by rw [h']))]
  · intro h
    show (if intModFin N hN (-(N : Int) + s + (j.val : Int)) =
      ⟨(intModFin N hN (-(N : Int) + s + (j.val : Int))).val, h⟩ then x j else R.zero) = x j
    rw [if_pos (Fin.ext rfl)]

theorem pillar1 : Pillar1ExactSurjectionAndKernelW := by
  intro R N m2 hN hm0 hmN
  obtain ⟨pi, hpi, hsurj⟩ := exists_pi R N m2 hN hm0 hmN (W2mod R N hN m2) rfl
    (W2mod_spec R N hN m2) (Kmod R N hN m2 ((N : Int) - (m2 : Int))) rfl (Kmod_spec R N hN m2 _)
  refine ⟨W2mod R N hN m2, Kmod R N hN m2 ((N : Int) - (m2 : Int)), pi, rfl, W2_decomp R N hN m2,
    K_decomp R N hN m2 _, W2mod_spec R N hN m2, Kmod_spec R N hN m2 _, hsurj, ?_, ?_, ?_, ?_⟩
  · intro x
    have hpi' : ∀ j : Fin m2, pi.toFun x j = lCoeff x.1.1 (-(m2 : Int) + (j.val : Int)) := hpi x
    show pi.toFun x = (Kmod R N hN m2 ((N : Int) - (m2 : Int))).zero ↔ InW m2 x.val
    constructor
    · intro h0
      refine ⟨?_, x.2.2⟩
      intro n hn
      by_cases hlow : n < -(m2 : Int)
      · exact x.2.1 n hlow
      · have h1 := congrFun h0 ⟨(n + m2).toNat, by omega⟩
        have h2 : lCoeff x.1.1 (-(m2 : Int) + (((n + m2).toNat : Nat) : Int)) = R.zero :=
          (hpi' ⟨(n + m2).toNat, by omega⟩).symm.trans h1
        have e : -(m2 : Int) + (((n + m2).toNat : Nat) : Int) = n := by omega
        rw [e] at h2
        exact h2
    · intro hW
      funext j
      exact (hpi' j).trans (hW.1 _ (by omega))
  · intro p hp; exact ⟨hp.1, inS_mono (by omega) hp.2⟩
  · intro p hp; exact ⟨inS_mono (by omega) hp.1, hp.2⟩
  · intro p; constructor
    · intro hp
      refine ⟨(p.1, lZero R), (lZero R, lShift (m2 : Int) p.2), ⟨hp.1, fun _ _ => rfl⟩,
        ⟨fun _ _ => rfl, ?_⟩, ?_⟩
      · intro n hn; rw [lCoeff_lShift]; exact hp.2 _ (by omega)
      · apply Prod.ext
        · apply lp_ext; intro n
          show lCoeff p.1 n = lCoeff (lAdd p.1 (lShift (-(m2 : Int)) (lZero R))) n
          rw [lCoeff_lAdd, lCoeff_lShift, lCoeff_lZero, rAddZero]
        · apply lp_ext; intro n
          show lCoeff p.2 n = lCoeff (lAdd (lZero R) (lShift (-(m2 : Int)) (lShift (m2 : Int) p.2))) n
          rw [lCoeff_lAdd, lCoeff_lShift, lCoeff_lShift, lCoeff_lZero, R.zero_add]
          congr 1; omega
    · rintro ⟨a, b, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro n hn
        show lCoeff (lAdd a.1 (lShift (-(m2 : Int)) b.1)) n = R.zero
        rw [lCoeff_lAdd, lCoeff_lShift, ha1 n hn, hb1 _ (by omega), R.zero_add]
      · intro n hn
        show lCoeff (lAdd a.2 (lShift (-(m2 : Int)) b.2)) n = R.zero
        rw [lCoeff_lAdd, lCoeff_lShift, ha2 n (by omega), hb2 _ (by omega), R.zero_add]

end OMA.S_mo_268164.Pf

theorem OMA.solution : type_of% @OMA.S_mo_268164.main := by
  exact ⟨OMA.S_mo_268164.Pf.pillar1, OMA.S_mo_268164.Pf.pillar2, OMA.S_mo_268164.Pf.pillar3,
    OMA.S_mo_268164.Pf.pillar4⟩

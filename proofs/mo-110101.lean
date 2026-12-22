import OMAStatements.S_mo_110101
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Int.Interval

namespace OMA.S_mo_110101

noncomputable section

namespace Pf

variable {R : Type} [CommRing R]

section DS
variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

theorem dsm_ext {x y : DirectSumMod R A} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr 1; funext i; exact h i

@[simp] theorem dsm_add_val (x y : DirectSumMod R A) (i : I) : (x + y).val i = x.val i + y.val i := rfl
@[simp] theorem dsm_neg_val (x : DirectSumMod R A) (i : I) : (-x).val i = -x.val i := rfl
@[simp] theorem dsm_zero_val (i : I) : (0 : DirectSumMod R A).val i = 0 := rfl
@[simp] theorem dsm_sub_val (x y : DirectSumMod R A) (i : I) : (x - y).val i = x.val i - y.val i := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] theorem dsm_smul_val (r : R) (x : DirectSumMod R A) (i : I) : (r • x).val i = r • x.val i := rfl

@[simp] theorem dsm_single_same (i : I) (x : A i) : (directSumSingle (R := R) (A := A) i x).val i = x := by
  simp [directSumSingle]

theorem dsm_single_ne {i j : I} (h : j ≠ i) (x : A i) : (directSumSingle (R := R) (A := A) i x).val j = 0 := by
  simp [directSumSingle, h]

theorem dsLift_eq {M : Type} [AddCommGroup M] [Module R M] (g : ∀ i, A i →ₗ[R] M)
    (a : DirectSumMod R A) (s : Finset I) (hs : ∀ i, i ∉ s → a.val i = 0) :
    directSumLift g a = ∑ i ∈ s, g i (a.val i) := by
  classical
  have hsum : ∀ (s t : Finset I), (∀ i, i ∉ s → a.val i = 0) → (∀ i, i ∉ t → a.val i = 0) →
      ∑ i ∈ s, g i (a.val i) = ∑ i ∈ t, g i (a.val i) := fun s t hs ht => by
    have h1 : ∑ i ∈ s, g i (a.val i) = ∑ i ∈ s ∪ t, g i (a.val i) :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [hs i hi, map_zero]
    have h2 : ∑ i ∈ t, g i (a.val i) = ∑ i ∈ s ∪ t, g i (a.val i) :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [ht i hi, map_zero]
    rw [h1, h2]
  exact hsum _ _ (Classical.choose_spec a.finite_support) hs

theorem dsLift_single {M : Type} [AddCommGroup M] [Module R M] (g : ∀ i, A i →ₗ[R] M)
    (i : I) (x : A i) : directSumLift g (directSumSingle (R := R) (A := A) i x) = g i x := by
  classical
  rw [dsLift_eq g _ {i} (fun j hj => dsm_single_ne (by simpa using hj) x)]
  simp

end DS

section HK
variable {C D E : CochainComplex R}

abbrev mkK (f : CochainMap C D) : HomK C D := Quotient.mk (homKSetoid C D) f

theorem mkK_add (f g : CochainMap C D) : mkK f + mkK g = mkK (f.add g) := rfl
theorem mkK_neg (f : CochainMap C D) : -mkK f = mkK f.neg := rfl
theorem mkK_zero : (0 : HomK C D) = mkK (CochainMap.zero C D) := rfl
theorem mkK_sub (f g : CochainMap C D) : mkK f - mkK g = mkK (f.add g.neg) := by
  rw [sub_eq_add_neg]; rfl
theorem mkK_smul (r : R) (f : CochainMap C D) : r • mkK f = mkK (f.smul r) := rfl
theorem postcompK_mk (P : CochainComplex R) (u : CochainMap C D) (f : CochainMap P C) :
    postcompK P u (mkK f) = mkK (u.comp f) := rfl
theorem mkK_eq_iff (f g : CochainMap C D) : mkK f = mkK g ↔ Nonempty (ChainHomotopy f g) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem cmap_ext {f g : CochainMap C D} (h : ∀ n x, f.f n x = g.f n x) : f = g := by
  cases f; cases g; congr 1; funext n; exact LinearMap.ext (h n)

theorem mkK_eq_of {f g : CochainMap C D} (h : ∀ n x, f.f n x = g.f n x) : mkK f = mkK g := by
  rw [cmap_ext h]

end HK

section CL
variable {I : Type} [Preorder I] [IsDirected I (· ≤ ·)]

theorem colim_mk_eq_iff (M : DirectedModSystem R I) (i j : I) (x : M.obj i) (y : M.obj j) :
    colimitModMk M i x = colimitModMk M j y ↔ ∃ k, ∃ (hik : i ≤ k) (hjk : j ≤ k), M.map hik x = M.map hjk y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem colim_mk_map (M : DirectedModSystem R I) {i j : I} (h : i ≤ j) (x : M.obj i) :
    colimitModMk M j (M.map h x) = colimitModMk M i x :=
  Quotient.sound ⟨j, le_refl j, h, by rw [M.map_id]⟩

theorem colim_exists_mk (M : DirectedModSystem R I) (z : FilteredColimitMod R M) :
    ∃ i x, colimitModMk M i x = z := by
  induction z using Quotient.inductionOn with
  | h a => exact ⟨a.1, a.2, rfl⟩

variable [Nonempty I]

theorem colim_mk_add (M : DirectedModSystem R I) (i : I) (x y : M.obj i) :
    colimitModMk M i x + colimitModMk M i y = colimitModMk M i (x + y) := by
  set k := Classical.choose (directed_of (· ≤ ·) i i)
  have hk := Classical.choose_spec (directed_of (· ≤ ·) i i)
  apply Quotient.sound
  refine ⟨k, le_refl k, hk.1, ?_⟩
  change M.map (le_refl k) (M.map hk.1 x + M.map hk.2 y) = M.map hk.1 (x + y)
  rw [M.map_id, map_add]

theorem colim_zero_eq (M : DirectedModSystem R I) (i : I) :
    (0 : FilteredColimitMod R M) = colimitModMk M i 0 := by
  change colimitModMk M (Classical.arbitrary I) 0 = colimitModMk M i 0
  obtain ⟨k, h1, h2⟩ := directed_of (· ≤ ·) (Classical.arbitrary I) i
  exact Quotient.sound ⟨k, h1, h2, by rw [map_zero, map_zero]⟩

theorem colim_mk_neg (M : DirectedModSystem R I) (i : I) (x : M.obj i) :
    -colimitModMk M i x = colimitModMk M i (-x) := rfl

theorem colim_mk_sub (M : DirectedModSystem R I) (i : I) (x y : M.obj i) :
    colimitModMk M i x - colimitModMk M i y = colimitModMk M i (x - y) := by
  rw [sub_eq_add_neg, colim_mk_neg, colim_mk_add, ← sub_eq_add_neg]

theorem colim_mk_smul (M : DirectedModSystem R I) (i : I) (r : R) (x : M.obj i) :
    r • colimitModMk M i x = colimitModMk M i (r • x) := rfl

theorem colim_mk_eq_zero_iff (M : DirectedModSystem R I) (i : I) (x : M.obj i) :
    colimitModMk M i x = 0 ↔ ∃ k, ∃ (hik : i ≤ k), M.map hik x = 0 := by
  rw [colim_zero_eq M i, colim_mk_eq_iff]
  constructor
  · rintro ⟨k, h1, h2, e⟩; exact ⟨k, h1, by rw [e, map_zero]⟩
  · rintro ⟨k, h1, e⟩; exact ⟨k, h1, h1, by rw [e, map_zero]⟩

theorem fin_ub {J : Type} (s : Finset J) (f : J → I) : ∃ M, ∀ j ∈ s, f j ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary I, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, h1, h2⟩ := directed_of (· ≤ ·) (f a) M
    refine ⟨N, fun j hj => ?_⟩
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact h1
    · exact le_trans (hM j hj) h2

end CL

section C2
variable {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

theorem conj2 {D E : DirectedSystem R I} (α : DirectedSystemMap D E)
    (hα : ∀ i, IsQuasiIso (α.map i)) : IsQuasiIso (colimitMap α) := by
  intro n
  constructor
  · intro x hx hw
    obtain ⟨w, hw⟩ := hw
    obtain ⟨i, x, rfl⟩ := colim_exists_mk _ x
    obtain ⟨j, w, rfl⟩ := colim_exists_mk _ w
    have hx' : colimitModMk (D.degSystem (n + 1 + 1)) i ((D.obj i).d (n + 1) x) = 0 := hx
    have hw' : colimitModMk (E.degSystem (n + 1)) j ((E.obj j).d n w) =
        colimitModMk (E.degSystem (n + 1)) i ((α.map i).f (n + 1) x) := hw
    obtain ⟨k, hik, hk⟩ := (colim_mk_eq_zero_iff _ _ _).1 hx'
    obtain ⟨m, hjm, him, hm⟩ := (colim_mk_eq_iff _ _ _ _ _).1 hw'
    obtain ⟨t, hkt, hmt⟩ := directed_of (· ≤ ·) k m
    have hk' : (D.map hik).f (n + 1 + 1) ((D.obj i).d (n + 1) x) = 0 := hk
    have hm' : (E.map hjm).f (n + 1) ((E.obj j).d n w) =
        (E.map him).f (n + 1) ((α.map i).f (n + 1) x) := hm
    have hcyc : (D.obj t).d (n + 1) ((D.map (le_trans hik hkt)).f (n + 1) x) = 0 := by
      rw [(D.map _).comm, D.map_comp hik hkt, hk', map_zero]
    have hbd : (E.obj t).d n ((E.map (le_trans hjm hmt)).f n w) =
        (α.map t).f (n + 1) ((D.map (le_trans hik hkt)).f (n + 1) x) := by
      rw [(E.map _).comm, E.map_comp hjm hmt, hm', ← E.map_comp him hmt, α.comm]
    obtain ⟨y, hy⟩ := (hα t n).1 _ hcyc ⟨_, hbd⟩
    refine ⟨colimitModMk (D.degSystem n) t y, ?_⟩
    change colimitModMk (D.degSystem (n + 1)) t ((D.obj t).d n y) = colimitModMk (D.degSystem (n + 1)) i x
    rw [hy]
    exact colim_mk_map (D.degSystem (n + 1)) (le_trans hik hkt) x
  · intro z hz
    obtain ⟨i, z, rfl⟩ := colim_exists_mk _ z
    have hz' : colimitModMk (E.degSystem (n + 1 + 1)) i ((E.obj i).d (n + 1) z) = 0 := hz
    obtain ⟨k, hik, hk⟩ := (colim_mk_eq_zero_iff _ _ _).1 hz'
    have hk' : (E.map hik).f (n + 1 + 1) ((E.obj i).d (n + 1) z) = 0 := hk
    obtain ⟨x, hx, w, hw⟩ := (hα k n).2 ((E.map hik).f (n + 1) z) (by rw [(E.map hik).comm, hk'])
    refine ⟨colimitModMk (D.degSystem (n + 1)) k x, ?_, colimitModMk (E.degSystem n) k w, ?_⟩
    · change colimitModMk (D.degSystem (n + 1 + 1)) k ((D.obj k).d (n + 1) x) = 0
      rw [hx]; exact (colim_zero_eq _ k).symm
    · change colimitModMk (E.degSystem (n + 1)) k ((α.map k).f (n + 1) x) -
          colimitModMk (E.degSystem (n + 1)) i z =
        colimitModMk (E.degSystem (n + 1)) k ((E.obj k).d n w)
      rw [← colim_mk_map (E.degSystem (n + 1)) hik z, colim_mk_sub]
      exact congrArg _ hw

end C2

section C3

theorem ds_d_single {I : Type} (F : I → CochainComplex R) (i : I) (n : ℤ) (x : (F i).X n) :
    (directSumComplex F).d n (directSumSingle (A := fun j => (F j).X n) i x) =
      directSumSingle (A := fun j => (F j).X (n + 1)) i ((F i).d n x) :=
  (directSumInl F i).comm n x

theorem dsm_bound {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (p : DirectSumMod R A) : ∃ N, ∀ k, N < k → p.val k = 0 := by
  obtain ⟨s, hs⟩ := p.finite_support
  exact ⟨s.sup id, fun k hk => hs k (fun hmem => absurd (Finset.le_sup (f := id) hmem) (by simpa using hk))⟩

variable (S : SeqSystem R)

theorem mapLe_succ (k : ℕ) (n : ℤ) (y : (S.obj k).X n) :
    ((seqToDirected S).map (Nat.le_succ k)).f n y = (S.step k).f n y := by
  have h1 : ∀ (a : ℕ) (ha : a = 1) (ea : k + a = k + 1),
      (ea ▸ S.iterStep k a).f n y = (S.step k).f n y := by
    intro a ha ea; subst ha; rfl
  exact h1 (k + 1 - k) (Nat.add_sub_cancel_left k 1) (Nat.add_sub_of_le (Nat.le_succ k))

theorem colim_mk_step (k : ℕ) (n : ℤ) (y : (S.obj k).X n) :
    colimitModMk ((seqToDirected S).degSystem n) (k + 1) ((S.step k).f n y) =
      colimitModMk ((seqToDirected S).degSystem n) k y := by
  have := colim_mk_map ((seqToDirected S).degSystem n) (Nat.le_succ k) y
  rw [← this]
  exact congrArg _ (mapLe_succ S k n y).symm

theorem oms_inj (n : ℤ) (u : DirectSumMod R (fun k => (S.obj k).X n))
    (hu : (oneMinusShift S).f n u = 0) : u = 0 := by
  have h0 : ∀ k, ((oneMinusShift S).f n u).val k = 0 := fun k => by rw [hu]; rfl
  have : ∀ k, u.val k = 0 := by
    intro k
    induction k with
    | zero => exact h0 0
    | succ k ih =>
      have h := h0 (k + 1)
      change u.val (k + 1) - (S.step k).f n (u.val k) = 0 at h
      rw [ih, map_zero, sub_zero] at h
      exact h
  exact dsm_ext this

def cumul (S : SeqSystem R) (n : ℤ) (p : DirectSumMod R (fun k => (S.obj k).X n)) :
    ∀ k, (S.obj k).X n
  | 0 => p.val 0
  | k + 1 => p.val (k + 1) + (S.step k).f n (cumul S n p k)

theorem cumul_tele (n : ℤ) (p : DirectSumMod R (fun k => (S.obj k).X n)) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), colimitModMk ((seqToDirected S).degSystem n) k (p.val k) =
      colimitModMk ((seqToDirected S).degSystem n) m (cumul S n p m) := by
  induction m with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← colim_mk_step S m n (cumul S n p m)]
    refine (colim_mk_add _ _ _ _).trans ?_
    show _ = colimitModMk ((seqToDirected S).degSystem n) (m + 1) (p.val (m + 1) + (S.step m).f n (cumul S n p m))
    exact congrArg (colimitModMk ((seqToDirected S).degSystem n) (m + 1)) (add_comm _ _)

def piS (S : SeqSystem R) (n : ℤ) :
    (directSumComplex S.obj).X n →ₗ[R] FilteredColimitMod R ((seqToDirected S).degSystem n) :=
  directSumLift (fun k => (colimitInl (seqToDirected S) k).f n)

theorem piS_inl (n : ℤ) (k : ℕ) (x : (S.obj k).X n) :
    piS S n ((directSumInl S.obj k).f n x) = colimitModMk ((seqToDirected S).degSystem n) k x := by
  unfold piS
  exact dsLift_single (fun k => (colimitInl (seqToDirected S) k).f n) k x

theorem pi_eq_cumul (n : ℤ) (p : DirectSumMod R (fun k => (S.obj k).X n)) (N : ℕ)
    (hN : ∀ k, N < k → p.val k = 0) :
    piS S n p = colimitModMk ((seqToDirected S).degSystem n) N (cumul S n p N) :=
  (dsLift_eq _ p (Finset.range (N + 1)) (fun k hk => hN k (by simp at hk; omega))).trans
    (cumul_tele S n p N)

theorem cumul_succ_of (n : ℤ) (p : DirectSumMod R (fun k => (S.obj k).X n)) (N : ℕ)
    (hN : ∀ k, N < k → p.val k = 0) (k : ℕ) (hk : N ≤ k) :
    cumul S n p (k + 1) = (S.step k).f n (cumul S n p k) := by
  show p.val (k + 1) + _ = _
  rw [hN (k + 1) (by omega), zero_add]

theorem mapLe_cumul (n : ℤ) (p : DirectSumMod R (fun k => (S.obj k).X n)) (N : ℕ)
    (hN : ∀ k, N < k → p.val k = 0) (d : ℕ) (h : N ≤ N + d) :
    ((seqToDirected S).map h).f n (cumul S n p N) = cumul S n p (N + d) := by
  induction d with
  | zero => exact (seqToDirected S).map_id N n _
  | succ d ih =>
    have e1 := (seqToDirected S).map_comp (Nat.le_add_right N d) (Nat.le_succ (N + d)) n (cumul S n p N)
    rw [ih (Nat.le_add_right N d), mapLe_succ, ← cumul_succ_of S n p N hN (N + d) (Nat.le_add_right N d)] at e1
    exact e1

theorem pi_ker (n : ℤ) (p : (directSumComplex S.obj).X n) (hp : piS S n p = 0) :
    ∃ u : (directSumComplex S.obj).X n, (oneMinusShift S).f n u = p := by
  obtain ⟨N, hN⟩ := dsm_bound (R := R) (A := fun k => (S.obj k).X n) p
  rw [pi_eq_cumul S n p N hN] at hp
  obtain ⟨M, hNM, hM⟩ := (colim_mk_eq_zero_iff _ _ _).1 hp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have hc : cumul S n p (N + d) = 0 := by rw [← mapLe_cumul S n p N hN d hNM]; exact hM
  have hz : ∀ j, cumul S n p (N + d + j) = 0 := by
    intro j
    induction j with
    | zero => exact hc
    | succ j ih => rw [← Nat.add_assoc, cumul_succ_of S n p N hN _ (by omega), ih, map_zero]
  refine ⟨(⟨cumul S n p, ⟨Finset.range (N + d), fun k hk => ?_⟩⟩ : DirectSumMod R (fun k => (S.obj k).X n)), ?_⟩
  · simp at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hz j
  · apply dsm_ext
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      show cumul S n p (k + 1) - (S.step k).f n (cumul S n p k) = p.val (k + 1)
      show p.val (k + 1) + (S.step k).f n (cumul S n p k) - (S.step k).f n (cumul S n p k) = p.val (k + 1)
      rw [add_sub_cancel_right]

theorem dsInl_d {I : Type} (F : I → CochainComplex R) (i : I) (n : ℤ) (x : (F i).X n) :
    (directSumComplex F).d n ((directSumInl F i).f n x) = (directSumInl F i).f (n + 1) ((F i).d n x) :=
  (directSumInl F i).comm n x

theorem oms_inj' (n : ℤ) (u : (directSumComplex S.obj).X n)
    (hu : (oneMinusShift S).f n u = 0) : u = 0 := oms_inj S n u hu

theorem conj3 : IsQuasiIso (telToColim S) := by
  intro n
  constructor
  · rintro ⟨p1, p2⟩ hx ⟨w, hw⟩
    obtain ⟨k, wk, rfl⟩ := colim_exists_mk _ w
    change (S.obj k).X n at wk
    have hx1 : (oneMinusShift S).f (n + 1 + 1) p1 + (directSumComplex S.obj).d (n + 1) p2 = 0 :=
      congrArg Prod.snd hx
    have hw' : colimitModMk ((seqToDirected S).degSystem (n + 1)) k ((S.obj k).d n wk) =
        piS S (n + 1) p2 := hw
    have hker : piS S (n + 1) (p2 - (directSumInl S.obj k).f (n + 1) ((S.obj k).d n wk)) = 0 := by
      rw [map_sub, piS_inl, ← hw', sub_self]
    obtain ⟨u, hu⟩ := pi_ker S (n + 1) _ hker
    have hp1 : p1 = -(directSumComplex S.obj).d (n + 1) u := by
      have h2 : (oneMinusShift S).f (n + 1 + 1) (p1 + (directSumComplex S.obj).d (n + 1) u) = 0 := by
        rw [map_add, ← (oneMinusShift S).comm, hu, map_sub, dsInl_d, (S.obj k).d_comp_d,
          map_zero, sub_zero]
        exact hx1
      exact eq_neg_of_add_eq_zero_left (oms_inj' S _ _ h2)
    refine ⟨(u, (directSumInl S.obj k).f n wk), ?_⟩
    apply Prod.ext
    · show -(directSumComplex S.obj).d (n + 1) u = p1
      rw [hp1]
    · show (oneMinusShift S).f (n + 1) u + (directSumComplex S.obj).d n ((directSumInl S.obj k).f n wk) = p2
      rw [hu, dsInl_d]
      exact sub_add_cancel _ _
  · intro z hz
    obtain ⟨k, zk, rfl⟩ := colim_exists_mk _ z
    change (S.obj k).X (n + 1) at zk
    have hz' : colimitModMk ((seqToDirected S).degSystem (n + 1 + 1)) k ((S.obj k).d (n + 1) zk) = 0 := hz
    obtain ⟨m, hkm, hm⟩ := (colim_mk_eq_zero_iff _ _ _).1 hz'
    have hzm : (S.obj m).d (n + 1) ((S.mapLe hkm).f (n + 1) zk) = 0 :=
      ((S.mapLe hkm).comm (n + 1) zk).trans hm
    refine ⟨((0 : (directSumComplex S.obj).X (n + 1 + 1)),
      (directSumInl S.obj m).f (n + 1) ((S.mapLe hkm).f (n + 1) zk)), ?_, 0, ?_⟩
    · apply Prod.ext
      · show -(directSumComplex S.obj).d (n + 1 + 1) 0 = 0
        rw [map_zero, neg_zero]
      · show (oneMinusShift S).f (n + 1 + 1) 0 + (directSumComplex S.obj).d (n + 1)
            ((directSumInl S.obj m).f (n + 1) ((S.mapLe hkm).f (n + 1) zk)) = 0
        rw [map_zero, zero_add, dsInl_d, hzm, map_zero]
    · show piS S (n + 1) ((directSumInl S.obj m).f (n + 1) ((S.mapLe hkm).f (n + 1) zk)) -
          colimitModMk ((seqToDirected S).degSystem (n + 1)) k zk =
        (filteredColimitComplex (seqToDirected S)).d n 0
      rw [piS_inl, map_zero]
      exact sub_eq_zero.mpr (colim_mk_map ((seqToDirected S).degSystem (n + 1)) hkm zk)

end C3

section C4B

theorem postcompK_comp {P C D E : CochainComplex R} (g : CochainMap D E) (f : CochainMap C D)
    (x : HomK P C) : postcompK P g (postcompK P f x) = postcompK P (g.comp f) x := by
  induction x using Quotient.inductionOn with
  | h h => rfl

theorem postcompK_id' {P C : CochainComplex R} (u : CochainMap C C) (hu : ∀ n y, u.f n y = y)
    (x : HomK P C) : postcompK P u x = x := by
  induction x using Quotient.inductionOn with
  | h h => exact mkK_eq_of (fun n y => hu n _)

theorem postcompK_zero' {P C D : CochainComplex R} (u : CochainMap C D) (hu : ∀ n y, u.f n y = 0)
    (x : HomK P C) : postcompK P u x = 0 := by
  induction x using Quotient.inductionOn with
  | h h => exact mkK_eq_of (fun n y => hu n _)

def dsProj {I : Type} (F : I → CochainComplex R) (i : I) : CochainMap (directSumComplex F) (F i) where
  f n := { toFun := fun a => a.val i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  comm _ _ := rfl

theorem dsHom_proj {I : Type} (P : CochainComplex R) (F : I → CochainComplex R)
    (a : DirectSumMod R (fun i => HomK P (F i))) (j : I) :
    postcompK P (dsProj F j) (directSumHomMap P F a) = a.val j := by
  classical
  obtain ⟨s, hs⟩ := a.finite_support
  unfold directSumHomMap
  rw [dsLift_eq _ a (insert j s) (fun i hi => hs i (fun h => hi (Finset.mem_insert_of_mem h))), map_sum,
    Finset.sum_eq_single j]
  · rw [postcompK_comp]
    exact postcompK_id' _ (fun n y => dsm_single_same (R := R) (A := fun i => (F i).X n) j y) _
  · intro i _ hij
    rw [postcompK_comp]
    exact postcompK_zero' _ (fun n y => dsm_single_ne (R := R) (A := fun i => (F i).X n) (Ne.symm hij) y) _
  · intro hj
    exact absurd (Finset.mem_insert_self j s) hj

theorem dsHom_inj {I : Type} (P : CochainComplex R) (F : I → CochainComplex R) :
    Function.Injective (directSumHomMap P F) := by
  intro a b hab
  apply dsm_ext
  intro j
  rw [← dsHom_proj P F a j, ← dsHom_proj P F b j, hab]

def cmSum {C D : CochainComplex R} {ι : Type} (s : Finset ι) (h : ι → CochainMap C D) :
    CochainMap C D where
  f n := ∑ i ∈ s, (h i).f n
  comm n x := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).comm n x)

theorem cmSum_f {C D : CochainComplex R} {ι : Type} (s : Finset ι) (h : ι → CochainMap C D)
    (n : ℤ) (x : C.X n) : (cmSum s h).f n x = ∑ i ∈ s, (h i).f n x :=
  LinearMap.sum_apply _ _ _

theorem mkK_cmSum {C D : CochainComplex R} {ι : Type} (s : Finset ι) (h : ι → CochainMap C D) :
    ∑ i ∈ s, mkK (h i) = mkK (cmSum s h) := by
  classical
  induction s using Finset.induction with
  | empty => exact mkK_eq_of (fun n x => by rw [cmSum_f]; rfl)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, mkK_add]
    exact mkK_eq_of (fun n x => by
      show (h a).f n x + (cmSum s h).f n x = (cmSum (insert a s) h).f n x
      rw [cmSum_f, cmSum_f, Finset.sum_insert ha])

theorem dsm_sum_val {I ι : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (s : Finset ι) (y : ι → DirectSumMod R A) (j : I) :
    (∑ i ∈ s, y i).val j = ∑ i ∈ s, (y i).val j := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dsm_add_val, ih]

theorem dsHom_surj_of {I : Type} (P : CochainComplex R) (F : I → CochainComplex R)
    (g : CochainMap P (directSumComplex F)) (s : Finset I)
    (hs : ∀ n x, ∀ i, i ∉ s → (g.f n x).val i = 0) :
    ∃ a, directSumHomMap P F a = mkK g := by
  classical
  refine ⟨⟨fun i => mkK ((dsProj F i).comp g), ⟨s, fun i hi => ?_⟩⟩, ?_⟩
  · exact mkK_eq_of (fun n x => hs n x i hi)
  · unfold directSumHomMap
    rw [dsLift_eq _ _ s (fun i hi => mkK_eq_of (fun n x => hs n x i hi))]
    simp only [postcompK_mk]
    rw [mkK_cmSum]
    refine mkK_eq_of (fun n x => ?_)
    rw [cmSum_f]
    apply dsm_ext
    intro j
    erw [dsm_sum_val]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j]
      · exact dsm_single_same (A := fun i => (F i).X n) j _
      · intro i _ hij; exact dsm_single_ne (A := fun i => (F i).X n) (Ne.symm hij) _
      · intro h; exact absurd hj h
    · rw [hs n x j hj]
      exact Finset.sum_eq_zero (fun i hi => dsm_single_ne (R := R) (A := fun i => (F i).X n)
        (by rintro rfl; exact hj hi) _)

-- strict perfect basics
theorem sp_triv (P : StrictPerfect R) (n : ℤ) (hn : n < P.lo ∨ P.hi < n) (x : P.toCochainComplex.X n) :
    x = 0 := by
  funext j
  have h0 := P.rank_eq_zero n hn
  have := j.2
  omega

def bv {r : ℕ} (j : Fin r) : Fin r → R := fun i => if j = i then 1 else 0

theorem lin_sum {r : ℕ} {M : Type} [AddCommGroup M] [Module R M] (f : (Fin r → R) →ₗ[R] M)
    (x : Fin r → R) : f x = ∑ j, x j • f (bv j) :=
  LinearMap.pi_apply_eq_sum_univ f x

def linOfVals {r : ℕ} {M : Type} [AddCommGroup M] [Module R M] (v : Fin r → M) :
    (Fin r → R) →ₗ[R] M where
  toFun x := ∑ j, x j • v j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem linOfVals_bv {r : ℕ} {M : Type} [AddCommGroup M] [Module R M] (v : Fin r → M) (j : Fin r) :
    linOfVals v (bv (R := R) j) = v j := by
  simp [linOfVals, bv]

theorem val_lin {r : ℕ} {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (f : (Fin r → R) →ₗ[R] DirectSumMod R A) (x : Fin r → R) (i : I) :
    (f x).val i = ∑ j, x j • (f (bv j)).val i := by
  rw [lin_sum f x, dsm_sum_val]
  rfl

theorem conj4b {I : Type} (P : StrictPerfect R) (F : I → CochainComplex R) :
    Function.Bijective (directSumHomMap P.toCochainComplex F) := by
  classical
  refine ⟨dsHom_inj _ F, fun z => ?_⟩
  induction z using Quotient.inductionOn with
  | h g =>
    let s : Finset I := (Finset.Icc P.lo P.hi).biUnion (fun n => Finset.univ.biUnion
      (fun j : Fin (P.rank n) => Classical.choose (g.f n (bv j)).finite_support))
    refine dsHom_surj_of _ F g s (fun n x i hi => ?_)
    by_cases hn : n < P.lo ∨ P.hi < n
    · rw [sp_triv P n hn x, map_zero]; rfl
    · have key : ∀ (f : (Fin (P.rank n) → R) →ₗ[R] DirectSumMod R (fun i => (F i).X n))
          (y : Fin (P.rank n) → R), (∀ j : Fin (P.rank n), (f (bv j)).val i = 0) → (f y).val i = 0 := by
        intro f y hf
        rw [val_lin f y i]
        exact Finset.sum_eq_zero (fun j _ => by rw [hf j, smul_zero])
      refine key (g.f n) x (fun j => ?_)
      have hmem : i ∉ Classical.choose (g.f n (bv j)).finite_support := by
        intro h
        apply hi
        simp only [s, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and]
        exact ⟨n, ⟨by omega, by omega⟩, j, h⟩
      exact Classical.choose_spec (g.f n (bv j)).finite_support i hmem

end C4B

section C4A

def Acyc (A : CochainComplex R) : Prop :=
  ∀ (n : ℤ) (z : A.X (n + 1)), A.d (n + 1) z = 0 → ∃ w : A.X n, A.d n w = z

def ProjDeg (Q : CochainComplex R) : Prop :=
  ∀ (n : ℤ) (A : CochainComplex R) (m : ℤ) (v : Q.X n →ₗ[R] A.X (m + 1)),
    (∀ x, ∃ y, A.d m y = v x) → ∃ h : Q.X n →ₗ[R] A.X m, ∀ x, A.d m (h x) = v x

def Bdd (Q : CochainComplex R) : Prop :=
  ∃ lo hi : ℤ, ∀ n, (n < lo ∨ hi < n) → ∀ x : Q.X n, x = 0

theorem proj_fin (r : ℕ) (A : CochainComplex R) (m : ℤ) (v : (Fin r → R) →ₗ[R] A.X (m + 1))
    (hv : ∀ x, ∃ y, A.d m y = v x) : ∃ h : (Fin r → R) →ₗ[R] A.X m, ∀ x, A.d m (h x) = v x := by
  let w : (Fin r → R) →ₗ[R] A.X m := linOfVals (fun j => Classical.choose (hv (bv j)))
  refine ⟨w, fun x => ?_⟩
  rw [lin_sum w x, map_sum, lin_sum v x]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul]
  congr 1
  show A.d m (linOfVals (fun j => Classical.choose (hv (bv j))) (bv j)) = v (bv j)
  rw [linOfVals_bv]
  exact Classical.choose_spec (hv (bv j))

theorem projDeg_sp (P : StrictPerfect R) : ProjDeg P.toCochainComplex :=
  fun n A m v hv => proj_fin (P.rank n) A m v hv

def shiftC (C : CochainComplex R) : CochainComplex R where
  X n := C.X (n + 1)
  d n := -C.d (n + 1)
  d_comp_d n x := by
    show (-C.d (n + 1 + 1)) ((-C.d (n + 1)) x) = 0
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]
    exact C.d_comp_d (n + 1) x

theorem projDeg_shift_sp (P : StrictPerfect R) : ProjDeg (shiftC P.toCochainComplex) :=
  fun n A m v hv => proj_fin (P.rank (n + 1)) A m v hv

theorem bdd_sp (P : StrictPerfect R) : Bdd P.toCochainComplex :=
  ⟨P.lo, P.hi, fun n hn x => sp_triv P n hn x⟩

theorem bdd_shift_sp (P : StrictPerfect R) : Bdd (shiftC P.toCochainComplex) :=
  ⟨P.lo - 1, P.hi - 1, fun n hn x => sp_triv P (n + 1) (by omega) x⟩

def GoodH {Q A : CochainComplex R} (u : CochainMap Q A) (h : ∀ n, Q.X (n + 1) →ₗ[R] A.X n)
    (N : ℤ) : Prop :=
  ∀ n, N ≤ n → ∀ x : Q.X (n + 1), u.f (n + 1) x = A.d n (h n x) + h (n + 1) (Q.d (n + 1) x)

theorem goodH_step {Q A : CochainComplex R} (hQ : ProjDeg Q) (hA : Acyc A) (u : CochainMap Q A)
    (h : ∀ n, Q.X (n + 1) →ₗ[R] A.X n) (N : ℤ) (hg : GoodH u h N) :
    ∃ h', GoodH u h' (N - 1) := by
  classical
  let v : Q.X (N - 1 + 1) →ₗ[R] A.X (N - 1 + 1) :=
    u.f (N - 1 + 1) - (h (N - 1 + 1)).comp (Q.d (N - 1 + 1))
  have hv : ∀ x, ∃ y, A.d (N - 1) y = v x := by
    intro x
    apply hA (N - 1) (v x)
    have e := hg (N - 1 + 1) (by omega) (Q.d (N - 1 + 1) x)
    rw [Q.d_comp_d, map_zero, add_zero] at e
    show A.d (N - 1 + 1) (u.f (N - 1 + 1) x - h (N - 1 + 1) (Q.d (N - 1 + 1) x)) = 0
    rw [map_sub, u.comm, e, sub_self]
  obtain ⟨φ, hφ⟩ := hQ (N - 1 + 1) A (N - 1) v hv
  refine ⟨Function.update h (N - 1) φ, fun n hn x => ?_⟩
  rcases eq_or_lt_of_le hn with hn' | hn'
  · subst hn'
    rw [Function.update_self, Function.update_of_ne (by omega : N - 1 + 1 ≠ N - 1), hφ x]
    show u.f (N - 1 + 1) x = (u.f (N - 1 + 1) x - h (N - 1 + 1) (Q.d (N - 1 + 1) x)) +
      h (N - 1 + 1) (Q.d (N - 1 + 1) x)
    exact (sub_add_cancel _ _).symm
  · rw [Function.update_of_ne (by omega : n ≠ N - 1), Function.update_of_ne (by omega : n + 1 ≠ N - 1)]
    exact hg n (by omega) x

theorem lift_null {Q A : CochainComplex R} (hQ : ProjDeg Q) (hB : Bdd Q) (hA : Acyc A)
    (u : CochainMap Q A) : Nonempty (ChainHomotopy u (CochainMap.zero Q A)) := by
  obtain ⟨lo, hi, hb⟩ := hB
  have claim : ∀ k : ℕ, ∃ h, GoodH u h (hi - k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun n hn x => ?_⟩
      rw [hb (n + 1) (Or.inr (by simp at hn; omega)) x]
      simp
    | succ k ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨h', hh'⟩ := goodH_step hQ hA u h _ hh
      refine ⟨h', ?_⟩
      have e : hi - ((k + 1 : ℕ) : ℤ) = hi - (k : ℤ) - 1 := by push_cast; ring
      rw [e]; exact hh'
  obtain ⟨h, hh⟩ := claim (hi - lo + 2).toNat
  refine ⟨⟨h, fun n x => ?_⟩⟩
  show u.f (n + 1) x - 0 = A.d n (h n x) + h (n + 1) (Q.d (n + 1) x)
  rw [sub_zero]
  have ht := Int.self_le_toNat (hi - lo + 2)
  by_cases hn : hi - ((hi - lo + 2).toNat : ℤ) ≤ n
  · exact hh n hn x
  · rw [hb (n + 1) (Or.inl (by omega)) x]
    simp

theorem cone_acyc {C D : CochainComplex R} (f : CochainMap C D) (hf : IsQuasiIso f) :
    Acyc (coneComplex f) := by
  rintro n ⟨c, e⟩ hz
  have hz1 : -C.d (n + 1 + 1) c = 0 := congrArg Prod.fst hz
  have hz2 : f.f (n + 1 + 1) c + D.d (n + 1) e = 0 := congrArg Prod.snd hz
  have hc : C.d (n + 1 + 1) c = 0 := neg_eq_zero.mp hz1
  obtain ⟨y, hy⟩ := (hf (n + 1)).1 c hc ⟨-e, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hz2).symm⟩
  have hz' : D.d (n + 1) (e + f.f (n + 1) y) = 0 := by
    rw [map_add, f.comm, hy]; exact (add_comm _ _).trans hz2
  obtain ⟨x, hx, w, hw⟩ := (hf n).2 (e + f.f (n + 1) y) hz'
  refine ⟨(x - y, -w), ?_⟩
  apply Prod.ext
  · show -C.d (n + 1) (x - y) = c
    rw [map_sub, hx, hy, zero_sub, neg_neg]
  · show f.f (n + 1) (x - y) + D.d n (-w) = e
    rw [map_sub, map_neg, ← hw]
    abel

def reidxG {F : ℤ → Type} (φ : ∀ n, F (n + 1)) (m : ℤ) : F m :=
  cast (congrArg F (Int.sub_add_cancel m 1)) (φ (m - 1))

theorem reidxG_succ {F : ℤ → Type} (φ : ∀ n, F (n + 1)) (n : ℤ) : reidxG φ (n + 1) = φ n := by
  unfold reidxG
  have key : ∀ (a : ℤ) (e : a + 1 = n + 1), cast (congrArg F e) (φ a) = φ n := by
    intro a e
    obtain rfl : a = n := by omega
    rfl
  exact key (n + 1 - 1) (Int.sub_add_cancel (n + 1) 1)

theorem conj4a (P : StrictPerfect R) {C D : CochainComplex R} (f : CochainMap C D)
    (hf : IsQuasiIso f) : Function.Bijective (postcompK P.toCochainComplex f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using Quotient.inductionOn with
    | h g' =>
    have ha' : mkK (f.comp g') = mkK (CochainMap.zero _ _) := ha
    obtain ⟨H⟩ := (mkK_eq_iff _ _).1 ha'
    let u : CochainMap (shiftC P.toCochainComplex) (coneComplex f) :=
      { f := fun n => LinearMap.prod (g'.f (n + 1)) (-(H.h n))
        comm := fun n x => by
          change P.toCochainComplex.X (n + 1) at x
          apply Prod.ext
          · show -C.d (n + 1) (g'.f (n + 1) x) = g'.f (n + 1 + 1) (-(P.toCochainComplex.d (n + 1) x))
            rw [g'.comm, map_neg]
          · show f.f (n + 1) (g'.f (n + 1) x) + D.d n (-(H.h n x)) =
              -(H.h (n + 1) (-(P.toCochainComplex.d (n + 1) x)))
            have e := H.homotopy n x
            change f.f (n + 1) (g'.f (n + 1) x) - 0 = _ at e
            rw [sub_zero] at e
            rw [map_neg, map_neg, neg_neg, e]
            abel }
    obtain ⟨K⟩ := lift_null (projDeg_shift_sp P) (bdd_shift_sp P) (cone_acyc f hf) u
    let φ : ∀ n, P.toCochainComplex.X (n + 1 + 1) →ₗ[R] C.X (n + 1) :=
      fun n => -((LinearMap.fst R (C.X (n + 1)) (D.X n)).comp (K.h n))
    let k : ∀ m, P.toCochainComplex.X (m + 1) →ₗ[R] C.X m :=
      reidxG (F := fun t => P.toCochainComplex.X (t + 1) →ₗ[R] C.X t) φ
    rw [mkK_zero]
    refine (mkK_eq_iff _ _).2 ⟨⟨k, fun m x => ?_⟩⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hk1 : k (n + 1) = φ n :=
      reidxG_succ (F := fun t => P.toCochainComplex.X (t + 1) →ₗ[R] C.X t) φ n
    have hk2 : k (n + 1 + 1) = φ (n + 1) :=
      reidxG_succ (F := fun t => P.toCochainComplex.X (t + 1) →ₗ[R] C.X t) φ (n + 1)
    have e := congrArg Prod.fst (K.homotopy n x)
    change g'.f (n + 1 + 1) x - 0 = -C.d (n + 1) (K.h n x).1 +
      (K.h (n + 1) (-(P.toCochainComplex.d (n + 1 + 1) x))).1 at e
    show g'.f (n + 1 + 1) x - 0 = C.d (n + 1) (k (n + 1) x) +
      k (n + 1 + 1) (P.toCochainComplex.d (n + 1 + 1) x)
    have e2 : (K.h (n + 1) (-(P.toCochainComplex.d (n + 1 + 1) x))).1 =
        -(K.h (n + 1) (P.toCochainComplex.d (n + 1 + 1) x)).1 :=
      congrArg Prod.fst (map_neg (K.h (n + 1)) (P.toCochainComplex.d (n + 1 + 1) x))
    have e3 : C.d (n + 1) (-(K.h n x).1) = -C.d (n + 1) (K.h n x).1 := map_neg _ _
    rw [hk1, hk2, e]
    show -C.d (n + 1) (K.h n x).1 + (K.h (n + 1) (-(P.toCochainComplex.d (n + 1 + 1) x))).1 =
      C.d (n + 1) (-(K.h n x).1) + -(K.h (n + 1) (P.toCochainComplex.d (n + 1 + 1) x)).1
    rw [e2, e3]
  · intro z
    induction z using Quotient.inductionOn with
    | h g =>
    let u : CochainMap P.toCochainComplex (coneComplex f) :=
      { f := fun n => LinearMap.prod 0 (g.f n)
        comm := fun n x => by
          apply Prod.ext
          · show -C.d (n + 1) 0 = 0
            rw [map_zero, neg_zero]
          · show f.f (n + 1) 0 + D.d n (g.f n x) = g.f (n + 1) (P.toCochainComplex.d n x)
            rw [map_zero, zero_add, g.comm] }
    obtain ⟨H⟩ := lift_null (projDeg_sp P) (bdd_sp P) (cone_acyc f hf) u
    let φ : ∀ n, P.toCochainComplex.X (n + 1) →ₗ[R] C.X (n + 1) :=
      fun n => (LinearMap.fst R (C.X (n + 1)) (D.X n)).comp (H.h n)
    have hφ : ∀ n x, C.d (n + 1) (φ n x) = φ (n + 1) (P.toCochainComplex.d (n + 1) x) := by
      intro n x
      have e := congrArg Prod.fst (H.homotopy n x)
      change (0 : C.X (n + 1 + 1)) - 0 = -C.d (n + 1) (H.h n x).1 +
        (H.h (n + 1) (P.toCochainComplex.d (n + 1) x)).1 at e
      rw [sub_zero] at e
      exact neg_add_eq_zero.mp e.symm
    let g' : CochainMap P.toCochainComplex C :=
      { f := reidxG (F := fun t => P.toCochainComplex.X t →ₗ[R] C.X t) φ
        comm := fun m x => by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          rw [reidxG_succ (F := fun t => P.toCochainComplex.X t →ₗ[R] C.X t) φ n,
            reidxG_succ (F := fun t => P.toCochainComplex.X t →ₗ[R] C.X t) φ (n + 1)]
          exact hφ n x }
    refine ⟨mkK g', ?_⟩
    show mkK (f.comp g') = mkK g
    symm
    refine (mkK_eq_iff _ _).2 ⟨⟨fun n => (LinearMap.snd R (C.X (n + 1)) (D.X n)).comp (H.h n),
      fun n x => ?_⟩⟩
    have e := congrArg Prod.snd (H.homotopy n x)
    change g.f (n + 1) x - 0 = (f.f (n + 1) (H.h n x).1 + D.d n (H.h n x).2) +
      (H.h (n + 1) (P.toCochainComplex.d (n + 1) x)).2 at e
    rw [sub_zero] at e
    have hg' : g'.f (n + 1) x = (H.h n x).1 := by
      show reidxG (F := fun t => P.toCochainComplex.X t →ₗ[R] C.X t) φ (n + 1) x = _
      rw [reidxG_succ (F := fun t => P.toCochainComplex.X t →ₗ[R] C.X t) φ n]
      rfl
    show g.f (n + 1) x - f.f (n + 1) (g'.f (n + 1) x) =
      D.d n (H.h n x).2 + (H.h (n + 1) (P.toCochainComplex.d (n + 1) x)).2
    rw [hg', e]
    abel

theorem conj4d (P : StrictPerfect R) (S : SeqSystem R) :
    Function.Bijective (postcompK P.toCochainComplex (telToColim S)) :=
  conj4a P (telToColim S) (conj3 S)

end C4A

section C4C
variable {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

def cInl (M : DirectedModSystem R I) (i : I) : M.obj i →ₗ[R] FilteredColimitMod R M where
  toFun := colimitModMk M i
  map_add' x y := (colim_mk_add M i x y).symm
  map_smul' _ _ := rfl

theorem liftA (M : DirectedModSystem R I) {r : ℕ} (v : (Fin r → R) →ₗ[R] FilteredColimitMod R M) :
    ∃ i, ∀ i', i ≤ i' → ∃ w : (Fin r → R) →ₗ[R] M.obj i', ∀ x, colimitModMk M i' (w x) = v x := by
  classical
  have hrep : ∀ j : Fin r, ∃ i x, colimitModMk M i x = v (bv j) := fun j => colim_exists_mk M _
  choose idx rep hrep using hrep
  obtain ⟨i, hi⟩ := fin_ub (Finset.univ : Finset (Fin r)) idx
  refine ⟨i, fun i' hii' => ?_⟩
  let w : (Fin r → R) →ₗ[R] M.obj i' :=
    linOfVals (fun j => M.map (le_trans (hi j (Finset.mem_univ j)) hii') (rep j))
  refine ⟨w, fun x => ?_⟩
  show ((cInl M i').comp w) x = v x
  rw [lin_sum ((cInl M i').comp w) x, lin_sum v x]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  show colimitModMk M i'
    (linOfVals (fun j => M.map (le_trans (hi j (Finset.mem_univ j)) hii') (rep j)) (bv j)) = v (bv j)
  rw [linOfVals_bv]
  exact (colim_mk_map M _ (rep j)).trans (hrep j)

theorem eqB (M : DirectedModSystem R I) {r : ℕ} (i : I) (w1 w2 : (Fin r → R) →ₗ[R] M.obj i)
    (h : ∀ x, colimitModMk M i (w1 x) = colimitModMk M i (w2 x)) :
    ∃ k, i ≤ k ∧ ∀ k' (hik' : i ≤ k'), k ≤ k' → ∀ x, M.map hik' (w1 x) = M.map hik' (w2 x) := by
  classical
  have hj : ∀ j : Fin r, ∃ k, ∃ (h1 : i ≤ k) (h2 : i ≤ k),
      M.map h1 (w1 (bv j)) = M.map h2 (w2 (bv j)) :=
    fun j => (colim_mk_eq_iff M i i _ _).1 (h (bv j))
  choose kk h1 h2 hkk using hj
  obtain ⟨k0, hk0⟩ := fin_ub (Finset.univ : Finset (Fin r)) kk
  obtain ⟨k, hk1, hk2⟩ := directed_of (· ≤ ·) k0 i
  refine ⟨k, hk2, fun k' hik' hkk' x => ?_⟩
  rw [lin_sum w1 x, lin_sum w2 x, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, map_smul]
  congr 1
  have hle : kk j ≤ k' := le_trans (hk0 j (Finset.mem_univ j)) (le_trans hk1 hkk')
  have e1 : M.map hik' (w1 (bv j)) = M.map hle (M.map (h1 j) (w1 (bv j))) := M.map_comp (h1 j) hle _
  have e2 : M.map hik' (w2 (bv j)) = M.map hle (M.map (h2 j) (w2 (bv j))) := M.map_comp (h2 j) hle _
  rw [e1, e2, hkk j]

theorem fin_ub_Z (a b : ℤ) (k0 : ℤ → I) (i : I) : ∃ K, i ≤ K ∧ ∀ n, a ≤ n → n ≤ b → k0 n ≤ K := by
  obtain ⟨M, hM⟩ := fin_ub (Finset.Icc a b) k0
  obtain ⟨K, h1, h2⟩ := directed_of (· ≤ ·) M i
  exact ⟨K, h2, fun n ha hb => le_trans (hM n (Finset.mem_Icc.mpr ⟨ha, hb⟩)) h1⟩

theorem conj4c (P : StrictPerfect R) (D : DirectedSystem R I) :
    Function.Bijective (colimitHomMap P.toCochainComplex D) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨i, a, rfl⟩ := colim_exists_mk _ z
    induction a using Quotient.inductionOn with
    | h f =>
    have hz' : mkK ((colimitInl D i).comp f) = mkK (CochainMap.zero _ _) := hz
    obtain ⟨H⟩ := (mkK_eq_iff _ _).1 hz'
    have s1 : ∀ n, ∃ k0, ∀ k', k0 ≤ k' → ∃ w : P.toCochainComplex.X (n + 1) →ₗ[R] (D.obj k').X n,
        ∀ x, colimitModMk (D.degSystem n) k' (w x) = H.h n x :=
      fun n => liftA (D.degSystem n) (H.h n)
    choose k0 hk0 using s1
    obtain ⟨K, hiK, hK⟩ := fin_ub_Z (P.lo - 1) (P.hi - 1) k0 i
    have s2 : ∀ n, ∃ w : P.toCochainComplex.X (n + 1) →ₗ[R] (D.obj K).X n,
        ∀ x, colimitModMk (D.degSystem n) K (w x) = H.h n x := by
      intro n
      by_cases hn : P.lo - 1 ≤ n ∧ n ≤ P.hi - 1
      · exact hk0 n K (hK n hn.1 hn.2)
      · refine ⟨0, fun x => ?_⟩
        rw [sp_triv P (n + 1) (by omega) x, map_zero, map_zero]
        exact (colim_zero_eq _ K).symm
    choose w hw using s2
    have s3 : ∀ n, ∃ k1, K ≤ k1 ∧ ∀ k' (hKk' : K ≤ k'), k1 ≤ k' → ∀ x : P.toCochainComplex.X (n + 1),
        (D.map hKk').f (n + 1) ((D.map hiK).f (n + 1) (f.f (n + 1) x)) =
        (D.map hKk').f (n + 1) ((D.obj K).d n (w n x) + w (n + 1) (P.toCochainComplex.d (n + 1) x)) := by
      intro n
      refine eqB (D.degSystem (n + 1)) K (((D.map hiK).f (n + 1)).comp (f.f (n + 1)))
        (((D.obj K).d n).comp (w n) + (w (n + 1)).comp (P.toCochainComplex.d (n + 1))) (fun x => ?_)
      change P.toCochainComplex.X (n + 1) at x
      have e := H.homotopy n x
      change colimitModMk (D.degSystem (n + 1)) i (f.f (n + 1) x) - 0 =
        (filteredColimitComplex D).d n (H.h n x) + H.h (n + 1) (P.toCochainComplex.d (n + 1) x) at e
      rw [sub_zero, ← hw n x, ← hw (n + 1) (P.toCochainComplex.d (n + 1) x)] at e
      show colimitModMk (D.degSystem (n + 1)) K ((D.map hiK).f (n + 1) (f.f (n + 1) x)) = _
      refine (colim_mk_map (D.degSystem (n + 1)) hiK (f.f (n + 1) x)).trans ?_
      rw [e]
      show colimitModMk (D.degSystem (n + 1)) K ((D.obj K).d n (w n x)) +
          colimitModMk (D.degSystem (n + 1)) K (w (n + 1) (P.toCochainComplex.d (n + 1) x)) =
        colimitModMk (D.degSystem (n + 1)) K
          ((D.obj K).d n (w n x) + w (n + 1) (P.toCochainComplex.d (n + 1) x))
      exact colim_mk_add _ _ _ _
    choose k1 hk1K hk1 using s3
    obtain ⟨K1, hKK1, hK1⟩ := fin_ub_Z (P.lo - 1) (P.hi - 1) k1 K
    have hnull : mkK ((D.map (le_trans hiK hKK1)).comp f) = 0 := by
      rw [mkK_zero]
      refine (mkK_eq_iff _ _).2 ⟨⟨fun n => ((D.map hKK1).f n).comp (w n), fun n x => ?_⟩⟩
      show (D.map (le_trans hiK hKK1)).f (n + 1) (f.f (n + 1) x) - 0 =
        (D.obj K1).d n ((D.map hKK1).f n (w n x)) +
          (D.map hKK1).f (n + 1) (w (n + 1) (P.toCochainComplex.d (n + 1) x))
      rw [sub_zero, D.map_comp hiK hKK1]
      by_cases hn : P.lo - 1 ≤ n ∧ n ≤ P.hi - 1
      · rw [hk1 n K1 hKK1 (hK1 n hn.1 hn.2) x, map_add, (D.map hKK1).comm]
      · rw [sp_triv P (n + 1) (by omega) x]
        simp
    have e1 : colimitModMk (homDirectedSystem P.toCochainComplex D) i (mkK f) =
        colimitModMk (homDirectedSystem P.toCochainComplex D) K1
          (mkK ((D.map (le_trans hiK hKK1)).comp f)) :=
      (colim_mk_map (homDirectedSystem P.toCochainComplex D) (le_trans hiK hKK1) (mkK f)).symm
    rw [e1, hnull]
    exact (colim_zero_eq _ K1).symm
  · intro z
    induction z using Quotient.inductionOn with
    | h g =>
    have s1 : ∀ n, ∃ k0, ∀ k', k0 ≤ k' → ∃ w : P.toCochainComplex.X n →ₗ[R] (D.obj k').X n,
        ∀ x, colimitModMk (D.degSystem n) k' (w x) = g.f n x :=
      fun n => liftA (D.degSystem n) (g.f n)
    choose k0 hk0 using s1
    obtain ⟨K, -, hK⟩ := fin_ub_Z P.lo P.hi k0 (Classical.arbitrary I)
    have s2 : ∀ n, ∃ w : P.toCochainComplex.X n →ₗ[R] (D.obj K).X n,
        ∀ x, colimitModMk (D.degSystem n) K (w x) = g.f n x := by
      intro n
      by_cases hn : P.lo ≤ n ∧ n ≤ P.hi
      · exact hk0 n K (hK n hn.1 hn.2)
      · refine ⟨0, fun x => ?_⟩
        rw [sp_triv P n (by omega) x, map_zero, map_zero]
        exact (colim_zero_eq _ K).symm
    choose w hw using s2
    have s3 : ∀ n, ∃ k1, K ≤ k1 ∧ ∀ k' (hKk' : K ≤ k'), k1 ≤ k' → ∀ x : P.toCochainComplex.X n,
        (D.map hKk').f (n + 1) ((D.obj K).d n (w n x)) =
          (D.map hKk').f (n + 1) (w (n + 1) (P.toCochainComplex.d n x)) := by
      intro n
      refine eqB (D.degSystem (n + 1)) K (((D.obj K).d n).comp (w n))
        ((w (n + 1)).comp (P.toCochainComplex.d n)) (fun x => ?_)
      change P.toCochainComplex.X n at x
      show colimitModMk (D.degSystem (n + 1)) K ((D.obj K).d n (w n x)) =
        colimitModMk (D.degSystem (n + 1)) K (w (n + 1) (P.toCochainComplex.d n x))
      rw [hw (n + 1)]
      show (filteredColimitComplex D).d n (colimitModMk (D.degSystem n) K (w n x)) = _
      rw [hw n, g.comm]
    choose k1 hk1K hk1 using s3
    obtain ⟨K1, hKK1, hK1⟩ := fin_ub_Z P.lo P.hi k1 K
    let g' : CochainMap P.toCochainComplex (D.obj K1) :=
      { f := fun n => ((D.map hKK1).f n).comp (w n)
        comm := fun n x => by
          show (D.obj K1).d n ((D.map hKK1).f n (w n x)) =
            (D.map hKK1).f (n + 1) (w (n + 1) (P.toCochainComplex.d n x))
          rw [(D.map hKK1).comm]
          by_cases hn : P.lo ≤ n ∧ n ≤ P.hi
          · exact hk1 n K1 hKK1 (hK1 n hn.1 hn.2) x
          · rw [sp_triv P n (by omega) x]
            simp }
    refine ⟨colimitModMk (homDirectedSystem P.toCochainComplex D) K1 (mkK g'), ?_⟩
    show mkK ((colimitInl D K1).comp g') = mkK g
    refine mkK_eq_of (fun n x => ?_)
    show colimitModMk (D.degSystem n) K1 ((D.map hKK1).f n (w n x)) = g.f n x
    exact (colim_mk_map (D.degSystem n) hKK1 (w n x)).trans (hw n x)

end C4C

section C1A

def trunc (F : ℕ → CochainComplex R) (k : ℕ) :
    CochainMap (directSumComplex F) (directSumComplex F) where
  f n :=
    { toFun := fun a => ⟨fun i => if i ≤ k then a.val i else 0, ⟨Finset.range (k + 1), fun i hi => by
          simp only [Finset.mem_range, not_lt] at hi
          simp only [show ¬ i ≤ k by omega, if_false]⟩⟩
      map_add' := fun a b => dsm_ext fun i => by
        show (if i ≤ k then a.val i + b.val i else 0) =
          (if i ≤ k then a.val i else 0) + (if i ≤ k then b.val i else 0)
        split_ifs <;> simp
      map_smul' := fun r a => dsm_ext fun i => by
        show (if i ≤ k then r • a.val i else 0) = r • (if i ≤ k then a.val i else 0)
        split_ifs <;> simp }
  comm n a := dsm_ext fun i => by
    show (F i).d n (if i ≤ k then a.val i else 0) = if i ≤ k then (F i).d n (a.val i) else 0
    split_ifs <;> simp

def telLift (S : SeqSystem R) (T : CochainComplex R) (c : ∀ k, CochainMap (S.obj k) T)
    (hc : ∀ k n x, (c (k + 1)).f n ((S.step k).f n x) = (c k).f n x) :
    CochainMap (telescopeComplex S) T where
  f n :=
    { toFun := fun p => directSumLift (fun k => (c k).f n) p.2
      map_add' := fun p q => map_add (directSumLift (fun k => (c k).f n)) p.2 q.2
      map_smul' := fun r p => map_smul (directSumLift (fun k => (c k).f n)) r p.2 }
  comm n p := by
    rcases p with ⟨p1, p2⟩
    have hadd : directSumLift (fun k => (c k).f (n + 1))
          (((oneMinusShift S).f (n + 1) p1 : DirectSumMod R (fun k => (S.obj k).X (n + 1))) +
           ((directSumComplex S.obj).d n p2 : DirectSumMod R (fun k => (S.obj k).X (n + 1)))) =
        directSumLift (fun k => (c k).f (n + 1)) ((oneMinusShift S).f (n + 1) p1) +
        directSumLift (fun k => (c k).f (n + 1)) ((directSumComplex S.obj).d n p2) :=
      map_add (directSumLift (fun k => (c k).f (n + 1))) _ _
    change T.d n (directSumLift (fun k => (c k).f n) p2) =
      directSumLift (fun k => (c k).f (n + 1))
        (((oneMinusShift S).f (n + 1) p1 : DirectSumMod R (fun k => (S.obj k).X (n + 1))) +
         ((directSumComplex S.obj).d n p2 : DirectSumMod R (fun k => (S.obj k).X (n + 1))))
    rw [hadd]
    have hkill : directSumLift (fun k => (c k).f (n + 1)) ((oneMinusShift S).f (n + 1) p1) = 0 := by
      obtain ⟨N, hN⟩ := dsm_bound (R := R) (A := fun k => (S.obj k).X (n + 1)) p1
      have htele : ∀ m, ∑ k ∈ Finset.range (m + 1),
          (c k).f (n + 1) (((oneMinusShift S).f (n + 1) p1).val k) = (c m).f (n + 1) (p1.val m) := by
        intro m
        induction m with
        | zero => rw [Finset.sum_range_one]; rfl
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          show (c m).f (n + 1) (p1.val m) +
            (c (m + 1)).f (n + 1) (p1.val (m + 1) - (S.step m).f (n + 1) (p1.val m)) = _
          rw [map_sub, hc]
          abel
      have hsupp : ∀ k, k ∉ Finset.range (N + 1 + 1) → ((oneMinusShift S).f (n + 1) p1).val k = 0 := by
        intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        show p1.val (j + 1) - (S.step j).f (n + 1) (p1.val j) = 0
        rw [hN (j + 1) (by omega), hN j (by omega), map_zero, sub_zero]
      rw [dsLift_eq _ _ (Finset.range (N + 1 + 1)) hsupp, htele (N + 1), hN (N + 1) (by omega), map_zero]
    rw [hkill, zero_add]
    obtain ⟨s, hs⟩ := p2.finite_support
    have hs2 : ∀ k, k ∉ s → ((directSumComplex S.obj).d n p2).val k = 0 := fun k hk => by
      show (S.obj k).d n (p2.val k) = 0
      rw [hs k hk, map_zero]
    rw [dsLift_eq _ p2 s hs, dsLift_eq _ ((directSumComplex S.obj).d n p2) s hs2, map_sum]
    exact Finset.sum_congr rfl (fun k _ => (c k).comm n (p2.val k))

theorem telLift_inl (S : SeqSystem R) (T : CochainComplex R) (c : ∀ k, CochainMap (S.obj k) T)
    (hc : ∀ k n x, (c (k + 1)).f n ((S.step k).f n x) = (c k).f n x) (k : ℕ) (n : ℤ)
    (x : (S.obj k).X n) : (telLift S T c hc).f n ((telInl S k).f n x) = (c k).f n x :=
  dsLift_single (fun k => (c k).f n) k x

theorem conj1_bwd (P : CochainComplex R)
    (hT : ∀ S : SeqSystem R, Function.Bijective (telHomMap P S))
    (F : ℕ → CochainComplex R) : Function.Bijective (directSumHomMap P F) := by
  classical
  refine ⟨dsHom_inj P F, fun z => ?_⟩
  induction z using Quotient.inductionOn with
  | h g =>
  let S : SeqSystem R := { obj := fun _ => directSumComplex F, step := fun k => trunc F k }
  have htt : ∀ k n x, (trunc F (k + 1)).f n ((S.step k).f n x) = (trunc F k).f n x := by
    intro k n x
    apply dsm_ext; intro i
    show (if i ≤ k + 1 then (if i ≤ k then x.val i else 0) else 0) = if i ≤ k then x.val i else 0
    by_cases h1 : i ≤ k
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      split_ifs <;> rfl
  let ψ := telLift S (directSumComplex F) (fun k => trunc F k) htt
  let r : ∀ n, (directSumComplex F).X n →ₗ[R] (directSumComplex S.obj).X n := fun n =>
    { toFun := fun a => (⟨fun k => (directSumInl F k).f n (a.val k), by
          obtain ⟨s, hs⟩ := a.finite_support
          exact ⟨s, fun k hk => by rw [hs k hk, map_zero]⟩⟩ :
            DirectSumMod R (fun k => (S.obj k).X n))
      map_add' := fun a b => dsm_ext fun k => map_add ((directSumInl F k).f n) (a.val k) (b.val k)
      map_smul' := fun c a => dsm_ext fun k => map_smul ((directSumInl F k).f n) c (a.val k) }
  let φ : CochainMap (directSumComplex F) (telescopeComplex S) :=
    { f := fun n => LinearMap.prod 0 (r n)
      comm := fun n a => by
        apply Prod.ext
        · show -(directSumComplex S.obj).d (n + 1) 0 = 0
          rw [map_zero, neg_zero]
        · show (oneMinusShift S).f (n + 1) 0 + (directSumComplex S.obj).d n (r n a) =
            r (n + 1) ((directSumComplex F).d n a)
          rw [map_zero, zero_add]
          apply dsm_ext; intro k
          exact dsInl_d F k n (a.val k) }
  have hψφ : ∀ n a, ψ.f n (φ.f n a) = a := by
    intro n a
    obtain ⟨s, hs⟩ := a.finite_support
    show directSumLift (fun k => (trunc F k).f n) (r n a) = a
    rw [dsLift_eq _ (r n a) s (fun k hk => by
      show (directSumInl F k).f n (a.val k) = 0
      rw [hs k hk, map_zero])]
    apply dsm_ext; intro i
    erw [dsm_sum_val]
    have hterm : ∀ k, ((trunc F k).f n ((directSumInl F k).f n (a.val k))).val i =
        if i = k then a.val i else 0 := by
      intro k
      show (if i ≤ k then ((directSumInl F k).f n (a.val k)).val i else 0) = _
      by_cases hik : i = k
      · subst hik
        rw [if_pos (le_refl i), if_pos rfl]
        exact dsm_single_same (R := R) (A := fun j => (F j).X n) i (a.val i)
      · rw [if_neg hik]
        split_ifs
        · exact dsm_single_ne (R := R) (A := fun j => (F j).X n) hik (a.val k)
        · rfl
    calc _ = ∑ k ∈ s, (if i = k then a.val i else 0) := Finset.sum_congr rfl (fun k _ => hterm k)
      _ = a.val i := by
        rw [Finset.sum_ite_eq]
        split_ifs with hi
        · rfl
        · exact (hs i hi).symm
  obtain ⟨y, hy⟩ := (hT S).2 (mkK (φ.comp g))
  obtain ⟨k, b, rfl⟩ := colim_exists_mk _ y
  induction b using Quotient.inductionOn with
  | h gk =>
  have hy' : mkK ((telInl S k).comp gk) = mkK (φ.comp g) := hy
  have h2 := congrArg (postcompK P ψ) hy'
  rw [postcompK_mk, postcompK_mk] at h2
  have e1 : mkK (ψ.comp ((telInl S k).comp gk)) = mkK ((trunc F k).comp gk) :=
    mkK_eq_of (fun n x => telLift_inl S (directSumComplex F) (fun k => trunc F k) htt k n (gk.f n x))
  have e2 : mkK (ψ.comp (φ.comp g)) = mkK g := mkK_eq_of (fun n x => hψφ n (g.f n x))
  rw [e1, e2] at h2
  obtain ⟨a, ha⟩ := dsHom_surj_of P F ((trunc F k).comp gk) (Finset.range (k + 1)) (fun n x i hi => by
    simp only [Finset.mem_range, not_lt] at hi
    show (if i ≤ k then _ else 0) = 0
    rw [if_neg (by omega)])
  exact ⟨a, ha.trans h2⟩

end C1A

section C1B

def shiftMap {C D : CochainComplex R} (f : CochainMap C D) : CochainMap (shiftC C) (shiftC D) where
  f n := f.f (n + 1)
  comm n x := by
    change C.X (n + 1) at x
    show -(D.d (n + 1) (f.f (n + 1) x)) = f.f (n + 1 + 1) (-(C.d (n + 1) x))
    rw [f.comm, map_neg]

def iotaS (S : SeqSystem R) : CochainMap (directSumComplex S.obj) (telescopeComplex S) where
  f n := LinearMap.prod 0 LinearMap.id
  comm n b := by
    apply Prod.ext
    · show -(directSumComplex S.obj).d (n + 1) 0 = 0
      rw [map_zero, neg_zero]
    · show (oneMinusShift S).f (n + 1) 0 + (directSumComplex S.obj).d n b =
        (directSumComplex S.obj).d n b
      rw [map_zero, zero_add]

theorem postcompK_congr {P C D : CochainComplex R} (u v : CochainMap C D)
    (h : ∀ n x, u.f n x = v.f n x) (a : HomK P C) : postcompK P u a = postcompK P v a := by
  rw [cmap_ext h]

theorem colim_mk_step_hom (P : CochainComplex R) (S : SeqSystem R) (j : ℕ) (a : HomK P (S.obj j)) :
    colimitModMk (homDirectedSystem P (seqToDirected S)) (j + 1) (postcompK P (S.step j) a) =
      colimitModMk (homDirectedSystem P (seqToDirected S)) j a := by
  have e := colim_mk_map (homDirectedSystem P (seqToDirected S)) (Nat.le_succ j) a
  refine Eq.trans ?_ e
  congr 1
  induction a using Quotient.inductionOn with
  | h f =>
    show mkK ((S.step j).comp f) = mkK (((seqToDirected S).map (Nat.le_succ j)).comp f)
    exact mkK_eq_of (fun n x => (mapLe_succ S j n (f.f n x)).symm)

theorem conj1_fwd_surj (P : CochainComplex R)
    (hF : ∀ F : ℕ → CochainComplex R, Function.Bijective (directSumHomMap P F))
    (S : SeqSystem R) : Function.Surjective (telHomMap P S) := by
  classical
  intro z
  induction z using Quotient.inductionOn with
  | h g =>
  let g1 : ∀ n, P.X n →ₗ[R] (directSumComplex S.obj).X (n + 1) := fun n =>
    (LinearMap.fst R ((directSumComplex S.obj).X (n + 1)) ((directSumComplex S.obj).X n)).comp (g.f n)
  let g2 : ∀ n, P.X n →ₗ[R] (directSumComplex S.obj).X n := fun n =>
    (LinearMap.snd R ((directSumComplex S.obj).X (n + 1)) ((directSumComplex S.obj).X n)).comp (g.f n)
  have hg1 : ∀ n x, -(directSumComplex S.obj).d (n + 1) (g1 n x) = g1 (n + 1) (P.d n x) :=
    fun n x => congrArg Prod.fst (g.comm n x)
  have hg2 : ∀ n x, (oneMinusShift S).f (n + 1) (g1 n x) + (directSumComplex S.obj).d n (g2 n x) =
      g2 (n + 1) (P.d n x) := fun n x => congrArg Prod.snd (g.comm n x)
  let G1 : CochainMap P (directSumComplex (fun k => shiftC (S.obj k))) :=
    { f := fun n => (g1 n : P.X n →ₗ[R] (directSumComplex (fun k => shiftC (S.obj k))).X n)
      comm := fun n x => by
        apply dsm_ext; intro k
        show -((S.obj k).d (n + 1) ((g1 n x).val k)) = (g1 (n + 1) (P.d n x)).val k
        rw [← hg1 n x]
        rfl }
  have hG1j : ∀ j, mkK ((dsProj (fun k => shiftC (S.obj k)) j).comp G1) = 0 := by
    intro j
    induction j with
    | zero =>
      rw [mkK_zero]
      refine (mkK_eq_iff _ _).2
        ⟨⟨fun n => ((dsProj S.obj 0).f (n + 1)).comp (g2 (n + 1)), fun n x => ?_⟩⟩
      have e := congrArg (fun y : (directSumComplex S.obj).X (n + 1 + 1) => y.val 0) (hg2 (n + 1) x)
      change (g1 (n + 1) x).val 0 + (S.obj 0).d (n + 1) ((g2 (n + 1) x).val 0) =
        (g2 (n + 1 + 1) (P.d (n + 1) x)).val 0 at e
      show (g1 (n + 1) x).val 0 - 0 = -((S.obj 0).d (n + 1) ((g2 (n + 1) x).val 0)) +
        (g2 (n + 1 + 1) (P.d (n + 1) x)).val 0
      rw [← e]; abel
    | succ j ih =>
      have hrel : mkK ((dsProj (fun k => shiftC (S.obj k)) (j + 1)).comp G1) =
          mkK ((shiftMap (S.step j)).comp ((dsProj (fun k => shiftC (S.obj k)) j).comp G1)) := by
        refine (mkK_eq_iff _ _).2
          ⟨⟨fun n => ((dsProj S.obj (j + 1)).f (n + 1)).comp (g2 (n + 1)), fun n x => ?_⟩⟩
        have e := congrArg (fun y : (directSumComplex S.obj).X (n + 1 + 1) => y.val (j + 1))
          (hg2 (n + 1) x)
        change ((g1 (n + 1) x).val (j + 1) - (S.step j).f (n + 1 + 1) ((g1 (n + 1) x).val j)) +
          (S.obj (j + 1)).d (n + 1) ((g2 (n + 1) x).val (j + 1)) =
            (g2 (n + 1 + 1) (P.d (n + 1) x)).val (j + 1) at e
        show (g1 (n + 1) x).val (j + 1) - (S.step j).f (n + 1 + 1) ((g1 (n + 1) x).val j) =
          -((S.obj (j + 1)).d (n + 1) ((g2 (n + 1) x).val (j + 1))) +
            (g2 (n + 1 + 1) (P.d (n + 1) x)).val (j + 1)
        rw [← e]; abel
      rw [hrel, ← postcompK_mk P (shiftMap (S.step j)) ((dsProj (fun k => shiftC (S.obj k)) j).comp G1),
        ih, map_zero]
  obtain ⟨a, ha⟩ := (hF (fun k => shiftC (S.obj k))).2 (mkK G1)
  have ha0 : a = 0 := by
    apply dsm_ext; intro j
    rw [← dsHom_proj P _ a j, ha]
    exact hG1j j
  rw [ha0, map_zero] at ha
  obtain ⟨H⟩ := (mkK_eq_iff _ _).1 (ha.symm.trans mkK_zero)
  let Hh : ∀ n, P.X (n + 1) →ₗ[R] (directSumComplex S.obj).X (n + 1) := fun n => H.h n
  have hH : ∀ n x, g1 (n + 1) x + (directSumComplex S.obj).d (n + 1) (Hh n x) =
      Hh (n + 1) (P.d (n + 1) x) := by
    intro n x
    have e : g1 (n + 1) x - 0 = -(directSumComplex S.obj).d (n + 1) (Hh n x) +
        Hh (n + 1) (P.d (n + 1) x) := H.homotopy n x
    rw [sub_zero] at e
    rw [e]; abel
  let Hp : ∀ m, P.X m →ₗ[R] (directSumComplex S.obj).X m :=
    reidxG (F := fun t => P.X t →ₗ[R] (directSumComplex S.obj).X t) Hh
  have hHp : ∀ n, Hp (n + 1) = Hh n := fun n =>
    reidxG_succ (F := fun t => P.X t →ₗ[R] (directSumComplex S.obj).X t) Hh n
  let g2' : CochainMap P (directSumComplex S.obj) :=
    { f := fun m => g2 m - ((oneMinusShift S).f m).comp (Hp m)
      comm := fun m x => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        show (directSumComplex S.obj).d (n + 1)
            (g2 (n + 1) x - (oneMinusShift S).f (n + 1) (Hp (n + 1) x)) =
          g2 (n + 1 + 1) (P.d (n + 1) x) -
            (oneMinusShift S).f (n + 1 + 1) (Hp (n + 1 + 1) (P.d (n + 1) x))
        rw [hHp, hHp, map_sub, (oneMinusShift S).comm, ← hg2 (n + 1) x, ← hH n x, map_add]
        abel }
  have hgg : mkK g = mkK ((iotaS S).comp g2') := by
    refine (mkK_eq_iff _ _).2 ⟨⟨fun n => LinearMap.prod (Hh n) 0, fun n x => ?_⟩⟩
    apply Prod.ext
    · show g1 (n + 1) x - 0 = -(directSumComplex S.obj).d (n + 1) (Hh n x) + Hh (n + 1) (P.d (n + 1) x)
      rw [← hH n x]; abel
    · show g2 (n + 1) x - (g2 (n + 1) x - (oneMinusShift S).f (n + 1) (Hp (n + 1) x)) =
        ((oneMinusShift S).f (n + 1) (Hh n x) + (directSumComplex S.obj).d n 0) + 0
      rw [hHp, map_zero]; abel
  obtain ⟨b, hb⟩ := (hF S.obj).2 (mkK g2')
  obtain ⟨s, hs⟩ := b.finite_support
  refine ⟨∑ k ∈ s, colimitModMk (homDirectedSystem P (seqToDirected S)) k (b.val k), ?_⟩
  rw [map_sum]
  show ∑ k ∈ s, postcompK P (telInl S k) (b.val k) = mkK g
  rw [hgg, ← postcompK_mk, ← hb]
  unfold directSumHomMap
  rw [dsLift_eq _ b s hs, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [postcompK_comp]
  exact postcompK_congr _ _ (fun n x => rfl) _

theorem inj_core (P : CochainComplex R)
    (hF : ∀ F : ℕ → CochainComplex R, Function.Bijective (directSumHomMap P F))
    (S : SeqSystem R) (k : ℕ) (b : CochainMap P (S.obj k))
    (hy : mkK ((telInl S k).comp b) = 0) :
    colimitModMk (homDirectedSystem P (seqToDirected S)) k (mkK b) = 0 := by
  classical
  have hy' : mkK ((telInl S k).comp b) = mkK (CochainMap.zero _ _) := hy
  obtain ⟨H⟩ := (mkK_eq_iff _ _).1 hy'
  let H1 : ∀ n, P.X (n + 1) →ₗ[R] (directSumComplex S.obj).X (n + 1) := fun n =>
    (LinearMap.fst R ((directSumComplex S.obj).X (n + 1)) ((directSumComplex S.obj).X n)).comp (H.h n)
  let H2 : ∀ n, P.X (n + 1) →ₗ[R] (directSumComplex S.obj).X n := fun n =>
    (LinearMap.snd R ((directSumComplex S.obj).X (n + 1)) ((directSumComplex S.obj).X n)).comp (H.h n)
  have e1 : ∀ n x, (directSumComplex S.obj).d (n + 1) (H1 n x) = H1 (n + 1) (P.d (n + 1) x) := by
    intro n x
    have e := congrArg Prod.fst (H.homotopy n x)
    change (0 : (directSumComplex S.obj).X (n + 1 + 1)) - 0 =
      -(directSumComplex S.obj).d (n + 1) (H1 n x) + H1 (n + 1) (P.d (n + 1) x) at e
    rw [sub_zero] at e
    exact neg_add_eq_zero.mp e.symm
  have e2 : ∀ n x, (directSumInl S.obj k).f (n + 1) (b.f (n + 1) x) =
      ((oneMinusShift S).f (n + 1) (H1 n x) + (directSumComplex S.obj).d n (H2 n x)) +
        H2 (n + 1) (P.d (n + 1) x) := by
    intro n x
    have e := congrArg Prod.snd (H.homotopy n x)
    change (directSumInl S.obj k).f (n + 1) (b.f (n + 1) x) - 0 =
      ((oneMinusShift S).f (n + 1) (H1 n x) + (directSumComplex S.obj).d n (H2 n x)) +
        H2 (n + 1) (P.d (n + 1) x) at e
    rw [sub_zero] at e
    exact e
  let c : CochainMap P (directSumComplex S.obj) :=
    { f := reidxG (F := fun t => P.X t →ₗ[R] (directSumComplex S.obj).X t) H1
      comm := fun m x => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [reidxG_succ (F := fun t => P.X t →ₗ[R] (directSumComplex S.obj).X t) H1 n,
          reidxG_succ (F := fun t => P.X t →ₗ[R] (directSumComplex S.obj).X t) H1 (n + 1)]
        exact e1 n x }
  have hc : ∀ n, c.f (n + 1) = H1 n := fun n =>
    reidxG_succ (F := fun t => P.X t →ₗ[R] (directSumComplex S.obj).X t) H1 n
  have hδne : ∀ j, j ≠ k → mkK ((dsProj S.obj j).comp ((directSumInl S.obj k).comp b)) = 0 := by
    intro j hj
    rw [mkK_zero]
    exact mkK_eq_of (fun n x => dsm_single_ne (R := R) (A := fun i => (S.obj i).X n) hj _)
  have hδeq : mkK ((dsProj S.obj k).comp ((directSumInl S.obj k).comp b)) = mkK b :=
    mkK_eq_of (fun n x => dsm_single_same (R := R) (A := fun i => (S.obj i).X n) k _)
  have R0 : mkK ((dsProj S.obj 0).comp ((directSumInl S.obj k).comp b)) =
      mkK ((dsProj S.obj 0).comp c) := by
    refine (mkK_eq_iff _ _).2 ⟨⟨fun n => ((dsProj S.obj 0).f n).comp (H2 n), fun n x => ?_⟩⟩
    have e := congrArg (fun y : (directSumComplex S.obj).X (n + 1) => y.val 0) (e2 n x)
    change ((directSumInl S.obj k).f (n + 1) (b.f (n + 1) x)).val 0 =
      ((H1 n x).val 0 + (S.obj 0).d n ((H2 n x).val 0)) + (H2 (n + 1) (P.d (n + 1) x)).val 0 at e
    show ((directSumInl S.obj k).f (n + 1) (b.f (n + 1) x)).val 0 - (c.f (n + 1) x).val 0 =
      (S.obj 0).d n ((H2 n x).val 0) + (H2 (n + 1) (P.d (n + 1) x)).val 0
    rw [hc, e]; abel
  have Rs : ∀ j, mkK (((dsProj S.obj (j + 1)).comp ((directSumInl S.obj k).comp b)).add
      ((S.step j).comp ((dsProj S.obj j).comp c))) = mkK ((dsProj S.obj (j + 1)).comp c) := by
    intro j
    refine (mkK_eq_iff _ _).2 ⟨⟨fun n => ((dsProj S.obj (j + 1)).f n).comp (H2 n), fun n x => ?_⟩⟩
    have e := congrArg (fun y : (directSumComplex S.obj).X (n + 1) => y.val (j + 1)) (e2 n x)
    change ((directSumInl S.obj k).f (n + 1) (b.f (n + 1) x)).val (j + 1) =
      (((H1 n x).val (j + 1) - (S.step j).f (n + 1) ((H1 n x).val j)) +
        (S.obj (j + 1)).d n ((H2 n x).val (j + 1))) + (H2 (n + 1) (P.d (n + 1) x)).val (j + 1) at e
    show (((directSumInl S.obj k).f (n + 1) (b.f (n + 1) x)).val (j + 1) +
        (S.step j).f (n + 1) ((c.f (n + 1) x).val j)) - (c.f (n + 1) x).val (j + 1) =
      (S.obj (j + 1)).d n ((H2 n x).val (j + 1)) + (H2 (n + 1) (P.d (n + 1) x)).val (j + 1)
    rw [hc, e]; abel
  let cm : ∀ j, HomK P (S.obj j) → FilteredColimitMod R (homDirectedSystem P (seqToDirected S)) :=
    fun j a => colimitModMk (homDirectedSystem P (seqToDirected S)) j a
  have cm_add : ∀ j (a a' : HomK P (S.obj j)), cm j a + cm j a' = cm j (a + a') :=
    fun j a a' => colim_mk_add (homDirectedSystem P (seqToDirected S)) j a a'
  have cm_step : ∀ j (a : HomK P (S.obj j)), cm (j + 1) (postcompK P (S.step j) a) = cm j a :=
    fun j a => colim_mk_step_hom P S j a
  have cm_zero : ∀ j, cm j 0 = 0 := fun j => (colim_zero_eq (homDirectedSystem P (seqToDirected S)) j).symm
  have claim : ∀ j, cm j (mkK ((dsProj S.obj j).comp c)) = if k ≤ j then cm k (mkK b) else 0 := by
    intro j
    induction j with
    | zero =>
      rw [← R0]
      by_cases hk : k = 0
      · subst hk
        rw [hδeq, if_pos (le_refl 0)]
      · rw [hδne 0 (Ne.symm hk), if_neg (by omega), cm_zero]
    | succ j ih =>
      have step1 : cm (j + 1) (mkK ((dsProj S.obj (j + 1)).comp c)) =
          cm (j + 1) (mkK ((dsProj S.obj (j + 1)).comp ((directSumInl S.obj k).comp b))) +
          cm j (mkK ((dsProj S.obj j).comp c)) := by
        rw [← Rs j, ← cm_step j (mkK ((dsProj S.obj j).comp c))]
        exact (cm_add (j + 1) (mkK ((dsProj S.obj (j + 1)).comp ((directSumInl S.obj k).comp b)))
          (postcompK P (S.step j) (mkK ((dsProj S.obj j).comp c)))).symm
      rw [step1, ih]
      by_cases h1 : k ≤ j
      · rw [hδne (j + 1) (by omega), if_pos h1, if_pos (by omega), cm_zero, zero_add]
      · by_cases h2 : k = j + 1
        · subst h2
          rw [hδeq, if_neg h1, if_pos (le_refl _), add_zero]
        · rw [hδne (j + 1) (Ne.symm h2), if_neg h1, if_neg (by omega), cm_zero, zero_add]
  obtain ⟨a, ha⟩ := (hF S.obj).2 (mkK c)
  obtain ⟨s0, hs0⟩ := a.finite_support
  have hcj : ∀ j, j ∉ s0 → mkK ((dsProj S.obj j).comp c) = 0 := by
    intro j hj
    have := dsHom_proj P S.obj a j
    rw [ha, hs0 j hj] at this
    exact this
  have hj0 : s0.sup id + k + 1 ∉ s0 := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  have hfin := claim (s0.sup id + k + 1)
  rw [hcj _ hj0, if_pos (by omega), cm_zero] at hfin
  exact hfin.symm

theorem conj1_fwd_inj (P : CochainComplex R)
    (hF : ∀ F : ℕ → CochainComplex R, Function.Bijective (directSumHomMap P F))
    (S : SeqSystem R) : Function.Injective (telHomMap P S) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨k, a, rfl⟩ := colim_exists_mk _ y
  induction a using Quotient.inductionOn with
  | h b => exact inj_core P hF S k b hy

theorem conj1 (P : CochainComplex R) :
    (∀ F : ℕ → CochainComplex R, Function.Bijective (directSumHomMap P F)) ↔
      (∀ S : SeqSystem R, Function.Bijective (telHomMap P S)) :=
  ⟨fun hF S => ⟨conj1_fwd_inj P hF S, conj1_fwd_surj P hF S⟩, fun hT F => conj1_bwd P hT F⟩

end C1B

end Pf
end
end OMA.S_mo_110101

-- Problem: Compact objects in triangulated and infinity categories
-- Upstream: formal-conjectures statements/mo-110101.lean:0 (declaration OMA.S_mo_110101.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_110101.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ P
    exact OMA.S_mo_110101.Pf.conj1 P
  · intro R _ I _ _ _ D E α hα
    exact OMA.S_mo_110101.Pf.conj2 α hα
  · intro R _ S
    exact OMA.S_mo_110101.Pf.conj3 S
  · intro R _ P
    exact ⟨fun f hf => OMA.S_mo_110101.Pf.conj4a P f hf, fun F => OMA.S_mo_110101.Pf.conj4b P F,
      fun D => OMA.S_mo_110101.Pf.conj4c P D, fun S => OMA.S_mo_110101.Pf.conj4d P S⟩

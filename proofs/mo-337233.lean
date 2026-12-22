import OMAStatements.S_mo_337233

-- Problem: What subalgebras of $\mathfrak{so}(2n)$ or $\mathfrak{sp}(2n)$ are orthogonal to the centre of $\mathfrak{gl}(n)$?
-- Upstream: formal-conjectures statements/mo-337233.lean:0 (declaration OMA.S_mo_337233.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

namespace OMA.Sol337233

abbrev M8 := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ

abbrev Vec8 := Fin 4 ⊕ Fin 4 → ℂ

instance instLieRingM8 : LieRing M8 := LieRing.ofAssociativeRing

def Hm : M8 := fromBlocks (diagonal ![7, 1, -3, -5]) 0 0 (diagonal ![-7, -1, 3, 5])
def Fm : M8 := fromBlocks !![0,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,1,0] !![0,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,0]
                          !![0,0,0,-1; 0,1,0,0; 0,0,0,0; -1,0,0,0] !![0,0,0,0; 0,0,0,0; 0,0,0,-1; 0,0,0,0]
def Em : M8 := fromBlocks !![0,0,0,0; 0,0,0,0; 0,0,0,12; 0,0,0,0] !![0,0,0,-7; 0,16,0,0; 0,0,0,0; -7,0,0,0]
                          !![0,0,0,0; 0,0,15,0; 0,15,0,0; 0,0,0,0] !![0,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,-12,0]

set_option maxHeartbeats 4000000 in
theorem HE : Hm * Em - Em * Hm = (2:ℂ) • Em := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Em, Hm, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem HF : Hm * Fm - Fm * Hm = (-2:ℂ) • Fm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Fm, Hm, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem EF : Em * Fm - Fm * Em = Hm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Em, Fm, Hm, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks] <;> norm_num

theorem mem_sp {X : M8} (h : Xᵀ * Matrix.J (Fin 4) ℂ = Matrix.J (Fin 4) ℂ * (-X)) :
    X ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  exact h

set_option maxHeartbeats 4000000 in
theorem H_sp : Hm ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  apply mem_sp; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Hm, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]

set_option maxHeartbeats 4000000 in
theorem E_sp : Em ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  apply mem_sp; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Em, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]

set_option maxHeartbeats 4000000 in
theorem F_sp : Fm ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  apply mem_sp; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Fm, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]

theorem trH : Matrix.trace (OMA.S_mo_337233.centerGen 4 * Hm) = 0 := by
  simp [OMA.S_mo_337233.centerGen, Hm, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_four, Matrix.fromBlocks]; norm_num
theorem trE : Matrix.trace (OMA.S_mo_337233.centerGen 4 * Em) = 0 := by
  simp [OMA.S_mo_337233.centerGen, Em, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_four, Matrix.fromBlocks]
theorem trF : Matrix.trace (OMA.S_mo_337233.centerGen 4 * Fm) = 0 := by
  simp [OMA.S_mo_337233.centerGen, Fm, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_four, Matrix.fromBlocks]

def V : Submodule ℂ M8 := Submodule.span ℂ {Hm, Em, Fm}

theorem H_V : Hm ∈ V := Submodule.subset_span (by simp)
theorem E_V : Em ∈ V := Submodule.subset_span (by simp)
theorem F_V : Fm ∈ V := Submodule.subset_span (by simp)

theorem key : ∀ a ∈ ({Hm, Em, Fm} : Set M8), ∀ b ∈ ({Hm, Em, Fm} : Set M8), ⁅a, b⁆ ∈ V := by
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl)
  · rw [lie_self]; exact V.zero_mem
  · rw [Ring.lie_def, HE]; exact V.smul_mem _ E_V
  · rw [Ring.lie_def, HF]; exact V.smul_mem _ F_V
  · rw [← lie_skew, Ring.lie_def, HE]; exact V.neg_mem (V.smul_mem _ E_V)
  · rw [lie_self]; exact V.zero_mem
  · rw [Ring.lie_def, EF]; exact H_V
  · rw [← lie_skew, Ring.lie_def, HF]; exact V.neg_mem (V.smul_mem _ F_V)
  · rw [← lie_skew, Ring.lie_def, EF]; exact V.neg_mem H_V
  · rw [lie_self]; exact V.zero_mem

theorem lie_mem_V {x y : M8} (hx : x ∈ V) (hy : y ∈ V) : ⁅x, y⁆ ∈ V := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact key a ha b hb
    | zero => rw [lie_zero]; exact V.zero_mem
    | add b c _ _ hb hc => rw [lie_add]; exact V.add_mem hb hc
    | smul r b _ hb => rw [lie_smul]; exact V.smul_mem r hb
  | zero => rw [zero_lie]; exact V.zero_mem
  | add a c _ _ ha hc => rw [add_lie]; exact V.add_mem ha hc
  | smul r a _ ha => rw [smul_lie]; exact V.smul_mem r ha

def L : LieSubalgebra ℂ M8 := { V with lie_mem' := fun hx hy => lie_mem_V hx hy }

theorem mem_L {X : M8} : X ∈ L ↔ X ∈ V := Iff.rfl

def hv : Fin 4 ⊕ Fin 4 → ℂ := Sum.elim ![7, 1, -3, -5] ![-7, -1, 3, 5]

theorem Hm_eq : Hm = diagonal hv := by
  rw [Hm, hv, fromBlocks_diagonal]

theorem hv_inj : Function.Injective hv := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [hv] at h ⊢ <;> norm_num at h

theorem step1 (W : Submodule ℂ Vec8) (hW : ∀ X ∈ L, ∀ v ∈ W, X *ᵥ v ∈ W) (c : ℂ) (w : Vec8) (hw : w ∈ W) : (fun i => (hv i - c) * w i) ∈ W := by
  have h1 : Hm *ᵥ w ∈ W := hW Hm (mem_L.mpr H_V) w hw
  have h2 : (fun i => (hv i - c) * w i) = Hm *ᵥ w - c • w := by
    ext i
    simp [Hm_eq, mulVec_diagonal, sub_mul]
  rw [h2]
  exact W.sub_mem h1 (W.smul_mem c hw)

theorem step_prod (W : Submodule ℂ Vec8) (hW : ∀ X ∈ L, ∀ v ∈ W, X *ᵥ v ∈ W)
    (s : Finset (Fin 4 ⊕ Fin 4)) :
    ∀ w ∈ W, (fun i => (∏ m ∈ s, (hv i - hv m)) * w i) ∈ W := by
  induction s using Finset.induction_on with
  | empty => intro w hw; simpa using hw
  | insert a s ha ih =>
    intro w hw
    have := step1 W hW (hv a) _ (ih w hw)
    convert this using 1
    ext i
    rw [Finset.prod_insert ha]
    ring

theorem single_mem (W : Submodule ℂ Vec8) (hW : ∀ X ∈ L, ∀ v ∈ W, X *ᵥ v ∈ W)
    (v : Vec8) (hv0 : v ∈ W) (k : Fin 4 ⊕ Fin 4) (hk : v k ≠ 0) :
    Pi.single k (1:ℂ) ∈ W := by
  have hu := step_prod W hW (Finset.univ.erase k) v hv0
  set c : ℂ := ∏ m ∈ Finset.univ.erase k, (hv k - hv m) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Finset.prod_ne_zero_iff]
    intro m hm
    rw [sub_ne_zero]
    intro h
    exact (Finset.mem_erase.mp hm).1 (hv_inj h).symm
  have heq : (fun i => (∏ m ∈ Finset.univ.erase k, (hv i - hv m)) * v i)
      = (c * v k) • Pi.single k (1:ℂ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [hc]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩) (sub_self _)]
      simp [hik]
  rw [heq] at hu
  exact (W.smul_mem_iff (mul_ne_zero hc0 hk)).mp hu

theorem chain (W : Submodule ℂ Vec8) (hW : ∀ X ∈ L, ∀ v ∈ W, X *ᵥ v ∈ W)
    {X : M8} (hX : X ∈ V) {j j' : Fin 4 ⊕ Fin 4} {c : ℂ} (hc : c ≠ 0)
    (hXj : X *ᵥ Pi.single j (1:ℂ) = c • Pi.single j' (1:ℂ)) (hj : Pi.single j (1:ℂ) ∈ W) :
    Pi.single j' (1:ℂ) ∈ W := by
  have := hW X (mem_L.mpr hX) _ hj
  rw [hXj] at this
  exact (W.smul_mem_iff hc).mp this


theorem colE1 : Em *ᵥ Pi.single (Sum.inr 3) (1:ℂ) = (-7:ℂ) • Pi.single (Sum.inl 0) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colE2 : Em *ᵥ Pi.single (Sum.inr 2) (1:ℂ) = (-12:ℂ) • Pi.single (Sum.inr 3) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colE3 : Em *ᵥ Pi.single (Sum.inl 1) (1:ℂ) = (15:ℂ) • Pi.single (Sum.inr 2) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colE4 : Em *ᵥ Pi.single (Sum.inr 1) (1:ℂ) = (16:ℂ) • Pi.single (Sum.inl 1) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colE5 : Em *ᵥ Pi.single (Sum.inl 2) (1:ℂ) = (15:ℂ) • Pi.single (Sum.inr 1) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colE6 : Em *ᵥ Pi.single (Sum.inl 3) (1:ℂ) = (12:ℂ) • Pi.single (Sum.inl 2) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colE7 : Em *ᵥ Pi.single (Sum.inr 0) (1:ℂ) = (-7:ℂ) • Pi.single (Sum.inl 3) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Em, mulVec, dotProduct, Pi.single_apply, fromBlocks]

theorem colF1 : Fm *ᵥ Pi.single (Sum.inl 0) (1:ℂ) = (-1:ℂ) • Pi.single (Sum.inr 3) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colF2 : Fm *ᵥ Pi.single (Sum.inr 3) (1:ℂ) = (-1:ℂ) • Pi.single (Sum.inr 2) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colF3 : Fm *ᵥ Pi.single (Sum.inr 2) (1:ℂ) = (1:ℂ) • Pi.single (Sum.inl 1) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colF4 : Fm *ᵥ Pi.single (Sum.inl 1) (1:ℂ) = (1:ℂ) • Pi.single (Sum.inr 1) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colF5 : Fm *ᵥ Pi.single (Sum.inr 1) (1:ℂ) = (1:ℂ) • Pi.single (Sum.inl 2) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colF6 : Fm *ᵥ Pi.single (Sum.inl 2) (1:ℂ) = (1:ℂ) • Pi.single (Sum.inl 3) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]
theorem colF7 : Fm *ᵥ Pi.single (Sum.inl 3) (1:ℂ) = (-1:ℂ) • Pi.single (Sum.inr 0) (1:ℂ) := by
  ext i; rcases i with i | i <;> fin_cases i <;>
    simp [Fm, mulVec, dotProduct, Pi.single_apply, fromBlocks]

theorem irred : OMA.S_mo_337233.IsIrreducibleAction L := by
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hv0 (funext hcon)
    have hk1 := single_mem W hW v hvW k hk
    have eE1 := chain W hW E_V (by norm_num) colE1
    have eE2 := chain W hW E_V (by norm_num) colE2
    have eE3 := chain W hW E_V (by norm_num) colE3
    have eE4 := chain W hW E_V (by norm_num) colE4
    have eE5 := chain W hW E_V (by norm_num) colE5
    have eE6 := chain W hW E_V (by norm_num) colE6
    have eE7 := chain W hW E_V (by norm_num) colE7
    have eF1 := chain W hW F_V (by norm_num) colF1
    have eF2 := chain W hW F_V (by norm_num) colF2
    have eF3 := chain W hW F_V (by norm_num) colF3
    have eF4 := chain W hW F_V (by norm_num) colF4
    have eF5 := chain W hW F_V (by norm_num) colF5
    have eF6 := chain W hW F_V (by norm_num) colF6
    have eF7 := chain W hW F_V (by norm_num) colF7
    have h0 : Pi.single (Sum.inl 0) (1:ℂ) ∈ W := by
      rcases k with k | k <;> fin_cases k
      · exact hk1
      · exact eE1 (eE2 (eE3 hk1))
      · exact eE1 (eE2 (eE3 (eE4 (eE5 hk1))))
      · exact eE1 (eE2 (eE3 (eE4 (eE5 (eE6 hk1)))))
      · exact eE1 (eE2 (eE3 (eE4 (eE5 (eE6 (eE7 hk1))))))
      · exact eE1 (eE2 (eE3 (eE4 hk1)))
      · exact eE1 (eE2 hk1)
      · exact eE1 hk1
    have hall : ∀ j, Pi.single j (1:ℂ) ∈ W := by
      intro j
      rcases j with j | j <;> fin_cases j
      · exact h0
      · exact eF3 (eF2 (eF1 h0))
      · exact eF5 (eF4 (eF3 (eF2 (eF1 h0))))
      · exact eF6 (eF5 (eF4 (eF3 (eF2 (eF1 h0)))))
      · exact eF7 (eF6 (eF5 (eF4 (eF3 (eF2 (eF1 h0))))))
      · exact eF4 (eF3 (eF2 (eF1 h0)))
      · exact eF2 (eF1 h0)
      · exact eF1 h0
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin 4 ⊕ Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact hall i

theorem L_le_sp : L ≤ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  intro x hx
  have hle : V ≤ (LieAlgebra.Symplectic.sp (Fin 4) ℂ).toSubmodule := by
    rw [V, Submodule.span_le]
    rintro _ (rfl | rfl | rfl)
    exacts [H_sp, E_sp, F_sp]
  exact hle hx

theorem L_trace : ∀ X ∈ L, Matrix.trace (OMA.S_mo_337233.centerGen 4 * X) = 0 := by
  intro X hX
  change X ∈ V at hX
  induction hX using Submodule.span_induction with
  | mem x hx => rcases hx with rfl | rfl | rfl; exacts [trH, trE, trF]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

end OMA.Sol337233

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  exact ⟨4, OMA.Sol337233.L, by norm_num, OMA.Sol337233.L_le_sp, OMA.Sol337233.L_trace,
    OMA.Sol337233.irred⟩

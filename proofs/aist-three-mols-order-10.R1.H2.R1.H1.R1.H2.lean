import OMAReductions.R_aist_three_mols_order_10_R1_H2_R1_H1_R1

-- Step aist-three-mols-order-10.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction aist-three-mols-order-10.R1.H2.R1.H1.R1
-- Credit: @happyc0der
-- H2 := ∀ C : Fin 100 → Fin 5 → Fin 10,     (∀ i j : Fin 5, i ≠ j → Function.Bijective (fun u : Fin 100 => (C u i, C u j))) →     ∃ (A B : Fin 10 → Fin 10 → Fin 10) (G : SimpleGraph (Fin 10 × Fin 10))       (D : Set (Fin 10 × Fin 10)),       IsLatin A ∧ IsLatin B ∧ Orthogonal A B ∧       (∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨         A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)) ∧       (∀ r, ∃ a b : Fin 10, a ≠ b ∧ ∀ c, (r, c) ∈ D ↔ c = a ∨ c = b) ∧       ∃ f : (G.induce Dᶜ).Coloring (Fin 8),         ∃ F : G.Coloring (Fin 10),           (∀ v : (Dᶜ : Set (Fin 10 × Fin 10)), F v.1 = Fin.castAdd 2 (f v)) ∧           (∀ v : D, 8 ≤ (F v.1).val)

/-
Proof of hypothesis H2 of aist-three-mols-order-10.R1.H2.R1.H1.R1: every orthogonal array
OA(100, 5, 10, 2) yields an orthogonal pair of Latin squares, a two-cells-per-row remainder D
and an eight-colouring of the complement that extends to a ten-colouring of the conflict graph.

Columns 0 and 1 of the array index the cells (they are a bijection onto Fin 10 x Fin 10), so
cell (r, c) is the codeword g (r, c). Two codewords that agree in two distinct columns are equal.
Columns 2 and 3 give the orthogonal pair A, B; column 4 gives a third Latin square L, orthogonal
to A and B, so two conflicting cells always get different values of L: L properly colours the
conflict graph.
D is the set of cells where L takes the two spare symbols 8 and 9 (two cells per row), and the
eight-colouring of the complement is L itself, read in Fin 8.
-/

open OMA.S_aist_three_mols_order_10 SimpleGraph

theorem OMA.solution : OMA.R_aist_three_mols_order_10_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_aist_three_mols_order_10_R1_H2_R1_H1_R1.H2
  intro C hC
  let e : Fin 100 ≃ Fin 10 × Fin 10 := Equiv.ofBijective _ (hC 0 1 (by decide))
  let g : Fin 10 × Fin 10 → Fin 100 := e.symm
  have hg0 : ∀ p, C (g p) 0 = p.1 := fun p => congrArg Prod.fst (e.apply_symm_apply p)
  have hg1 : ∀ p, C (g p) 1 = p.2 := fun p => congrArg Prod.snd (e.apply_symm_apply p)
  have ginj : Function.Injective g := e.symm.injective
  have key : ∀ i j : Fin 5, i ≠ j → ∀ p q : Fin 10 × Fin 10,
      C (g p) i = C (g q) i → C (g p) j = C (g q) j → p = q := by
    intro i j hij p q hi hj
    apply ginj
    exact (hC i j hij).1 (Prod.ext hi hj)
  have latin : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → IsLatin (fun r c => C (g (r, c)) k) := by
    intro k hk0 hk1
    constructor
    · intro r
      rw [← Finite.injective_iff_bijective]
      intro c c' h
      have := key 0 k (Ne.symm hk0) (r, c) (r, c') (by rw [hg0, hg0]) h
      exact (Prod.mk.inj this).2
    · intro c
      rw [← Finite.injective_iff_bijective]
      intro r r' h
      have := key 1 k (Ne.symm hk1) (r, c) (r', c) (by rw [hg1, hg1]) h
      exact (Prod.mk.inj this).1
  let A : Fin 10 → Fin 10 → Fin 10 := fun r c => C (g (r, c)) 2
  let B : Fin 10 → Fin 10 → Fin 10 := fun r c => C (g (r, c)) 3
  let L : Fin 10 → Fin 10 → Fin 10 := fun r c => C (g (r, c)) 4
  have hA : IsLatin A := latin 2 (by decide) (by decide)
  have hB : IsLatin B := latin 3 (by decide) (by decide)
  have hL : IsLatin L := latin 4 (by decide) (by decide)
  have hAB : Orthogonal A B := by
    unfold Orthogonal
    rw [← Finite.injective_iff_bijective]
    intro p q h
    exact key 2 3 (by decide) p q (congrArg Prod.fst h) (congrArg Prod.snd h)
  let G : SimpleGraph (Fin 10 × Fin 10) :=
    { Adj := fun x y => x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
        A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.imp Eq.symm (Or.imp Eq.symm (Or.imp Eq.symm Eq.symm))⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  let D : Set (Fin 10 × Fin 10) := {p | 8 ≤ (L p.1 p.2).val}
  have Lvalid : ∀ x y : Fin 10 × Fin 10, G.Adj x y → L x.1 x.2 ≠ L y.1 y.2 := by
    intro x y hxy hL4
    obtain ⟨hne, h⟩ := hxy
    apply hne
    rcases h with h | h | h | h
    · exact key 0 4 (by decide) x y (by rw [hg0, hg0, h]) hL4
    · exact key 1 4 (by decide) x y (by rw [hg1, hg1, h]) hL4
    · exact key 2 4 (by decide) x y h hL4
    · exact key 3 4 (by decide) x y h hL4
  refine ⟨A, B, G, D, hA, hB, hAB, fun x y => Iff.rfl, ?_, ?_⟩
  · intro r
    let eL : Fin 10 ≃ Fin 10 := Equiv.ofBijective (L r) (hL.1 r)
    refine ⟨eL.symm 8, eL.symm 9, fun h => absurd (eL.symm.injective h) (by decide), ?_⟩
    intro c
    have h8 : c = eL.symm 8 ↔ L r c = 8 := by
      constructor
      · rintro rfl; exact eL.apply_symm_apply 8
      · intro h; rw [← h]; exact (eL.symm_apply_apply c).symm
    have h9 : c = eL.symm 9 ↔ L r c = 9 := by
      constructor
      · rintro rfl; exact eL.apply_symm_apply 9
      · intro h; rw [← h]; exact (eL.symm_apply_apply c).symm
    rw [h8, h9]
    show 8 ≤ (L r c).val ↔ _
    constructor
    · intro h
      have hlt := (L r c).isLt
      rcases (show (L r c).val = 8 ∨ (L r c).val = 9 by omega) with h' | h'
      · left; exact Fin.ext h'
      · right; exact Fin.ext h'
    · rintro (h | h) <;> rw [h] <;> decide
  · let f : (G.induce Dᶜ).Coloring (Fin 8) :=
      Coloring.mk (fun v => ⟨(L v.1.1 v.1.2).val, by
        have hv : ¬ (8 ≤ (L v.1.1 v.1.2).val) := v.2
        omega⟩)
        (by
          intro v w hvw heq
          have hadj : G.Adj v.1 w.1 := by simpa using hvw
          apply Lvalid v.1 w.1 hadj
          exact Fin.ext (by simpa using congrArg Fin.val heq))
    let F : G.Coloring (Fin 10) := Coloring.mk (fun x => L x.1 x.2) (fun h => Lvalid _ _ h)
    refine ⟨f, F, ?_, ?_⟩
    · intro v
      apply Fin.ext
      simp [F, f, Coloring.mk]
    · intro v
      exact v.2

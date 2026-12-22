import OMAStatements.S_mo_459901

-- Problem: Metrizing pointwise convergence of *sequences* of functionals in a dual space
-- Upstream: formal-conjectures statements/mo-459901.lean:0 (declaration OMA.S_mo_459901.main)
-- Credit: @happyc0der (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open Filter Topology

namespace MO459901

abbrev L1 := lp (fun _ : ℕ => ℝ) 1

def W : Submodule ℝ L1 where
  carrier := {x | ∃ C : ℝ, ∀ k, |x k| ≤ C * (1/2 : ℝ) ^ k}
  zero_mem' := ⟨0, fun k => by simp⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun k => ?_⟩
    have h1 := hC k
    have h2 := hD k
    simp only [lp.coeFn_add, Pi.add_apply]
    calc |x k + y k| ≤ |x k| + |y k| := abs_add_le _ _
      _ ≤ C * (1/2 : ℝ) ^ k + D * (1/2 : ℝ) ^ k := add_le_add h1 h2
      _ = (C + D) * (1/2 : ℝ) ^ k := by ring
  smul_mem' := by
    rintro c x ⟨C, hC⟩
    refine ⟨|c| * C, fun k => ?_⟩
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg c)

lemma single_mem (k : ℕ) (a : ℝ) : lp.single 1 k a ∈ W := by
  refine ⟨|a| * 2 ^ k, fun j => ?_⟩
  simp only [lp.single_apply]
  by_cases h : j = k
  · subst h
    simp only [Pi.single_eq_same]
    rw [mul_assoc, ← mul_pow]
    norm_num
  · rw [Pi.single_eq_of_ne h]
    simp only [abs_zero]
    positivity

noncomputable def e (k : ℕ) : W := ⟨lp.single (E := fun _ : ℕ => ℝ) 1 k 1, single_mem k 1⟩

lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  show ‖lp.single (E := fun _ : ℕ => ℝ) 1 k 1‖ = 1
  rw [lp.norm_single (by norm_num)]
  simp

lemma rep (φ : W →L[ℝ] ℝ) (x : W) :
    HasSum (fun k => (x : L1) k * φ (e k)) (φ x) := by
  have h1 : HasSum (fun i => lp.single 1 i ((x : L1) i)) (x : L1) :=
    lp.hasSum_single (by norm_num) (x : L1)
  have h2 : HasSum (fun i => (⟨lp.single 1 i ((x : L1) i), single_mem i _⟩ : W)) x := by
    rw [← (Topology.IsInducing.subtypeVal).hasSum_iff (g := W.subtype)]
    exact h1
  have h3 := φ.hasSum h2
  convert h3 using 1
  funext i
  have : (⟨lp.single 1 i ((x : L1) i), single_mem i _⟩ : W) = ((x : L1) i) • e i := by
    apply Subtype.ext
    show lp.single 1 i ((x : L1) i) = ((x : L1) i) • lp.single (E := fun _ : ℕ => ℝ) 1 i 1
    rw [← lp.single_smul]
    simp
  rw [this, map_smul, smul_eq_mul]

lemma abs_le_norm (φ : W →L[ℝ] ℝ) (k : ℕ) : |φ (e k)| ≤ ‖φ‖ := by
  have := φ.le_opNorm (e k)
  rw [norm_e, mul_one, Real.norm_eq_abs] at this
  exact this

lemma summable_d (φ ψ : W →L[ℝ] ℝ) :
    Summable (fun k => (1/2:ℝ)^k * |φ (e k) - ψ (e k)|) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_right ‖φ - ψ‖)
  have := abs_le_norm (φ - ψ) k
  simp only [ContinuousLinearMap.sub_apply] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

noncomputable def dist' (φ ψ : W →L[ℝ] ℝ) : ℝ := ∑' k, (1/2:ℝ)^k * |φ (e k) - ψ (e k)|

lemma eq_of_coeffs (φ ψ : W →L[ℝ] ℝ) (h : ∀ k, φ (e k) = ψ (e k)) : φ = ψ := by
  ext x
  have h1 := rep φ x
  have h2 := rep ψ x
  simp only [h] at h1
  exact h1.unique h2

noncomputable def dW : MetricSpace (W →L[ℝ] ℝ) where
  dist := dist'
  dist_self φ := by
    show dist' φ φ = 0
    simp [dist']
  dist_comm φ ψ := by
    show dist' φ ψ = dist' ψ φ
    simp only [dist', abs_sub_comm]
  dist_triangle φ ψ χ := by
    show dist' φ χ ≤ dist' φ ψ + dist' ψ χ
    unfold dist'
    rw [← (summable_d φ ψ).tsum_add (summable_d ψ χ)]
    refine (summable_d φ χ).tsum_le_tsum (fun k => ?_) ((summable_d φ ψ).add (summable_d ψ χ))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
  eq_of_dist_eq_zero := by
    intro φ ψ h
    change dist' φ ψ = 0 at h
    apply eq_of_coeffs
    intro k
    have h0 : HasSum (fun k => (1/2:ℝ)^k * |φ (e k) - ψ (e k)|) 0 := by
      have := (summable_d φ ψ).hasSum
      unfold dist' at h
      rwa [h] at this
    rw [hasSum_zero_iff_of_nonneg (fun k => by positivity)] at h0
    have := congrFun h0 k
    simpa [sub_eq_zero] using this

lemma pt_bound (φ ψ : W →L[ℝ] ℝ) (x : W) (C : ℝ)
    (hC : ∀ k, |(x : L1) k| ≤ C * (1/2:ℝ)^k) :
    |φ x - ψ x| ≤ C * dist' φ ψ := by
  have h := (rep φ x).sub (rep ψ x)
  have hle : ∀ k, |(x : L1) k * φ (e k) - (x : L1) k * ψ (e k)| ≤
      C * ((1/2:ℝ)^k * |φ (e k) - ψ (e k)|) := by
    intro k
    rw [← mul_sub, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC k) (abs_nonneg _)
  have hs : Summable (fun k => |(x : L1) k * φ (e k) - (x : L1) k * ψ (e k)|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hle ((summable_d φ ψ).mul_left C)
  rw [← h.tsum_eq]
  calc |∑' k, ((x : L1) k * φ (e k) - (x : L1) k * ψ (e k))|
      ≤ ∑' k, |(x : L1) k * φ (e k) - (x : L1) k * ψ (e k)| := by
        have := norm_tsum_le_tsum_norm
          (f := fun k => (x : L1) k * φ (e k) - (x : L1) k * ψ (e k)) (by simpa using hs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' k, C * ((1/2:ℝ)^k * |φ (e k) - ψ (e k)|) :=
        hs.tsum_le_tsum hle ((summable_d φ ψ).mul_left C)
    _ = C * dist' φ ψ := by rw [tsum_mul_left]; rfl

lemma schur (β : ℕ → ℕ → ℝ) (hsum : ∀ n, Summable (fun k => |β n k|))
    (hy : ∀ y : ℕ → ℝ, (∀ k, |y k| ≤ 1) →
      Tendsto (fun n => ∑' k, β n k * y k) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k, |β n k|) atTop (𝓝 0) := by
  have hcoord : ∀ k, Tendsto (fun n => β n k) atTop (𝓝 0) := by
    intro k
    have := hy (fun j => if j = k then 1 else 0) (fun j => by split_ifs <;> simp)
    refine this.congr (fun n => ?_)
    simp only [mul_ite, mul_one, mul_zero]
    exact tsum_ite_eq k (fun j => β n j)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let σ : (ℕ → Bool) → ℕ → ℝ := fun b k => if b k then 1 else -1
  have hσ : ∀ b k, |σ b k| ≤ 1 := by
    intro b k
    simp only [σ]
    split_ifs <;> simp
  have hbd : ∀ n b k, ‖β n k * σ b k‖ ≤ |β n k| := by
    intro n b k
    rw [Real.norm_eq_abs, abs_mul]
    calc |β n k| * |σ b k| ≤ |β n k| * 1 := mul_le_mul_of_nonneg_left (hσ b k) (abs_nonneg _)
      _ = |β n k| := mul_one _
  have hsm : ∀ n b, Summable (fun k => β n k * σ b k) := by
    intro n b
    exact Summable.of_norm_bounded (hsum n) (fun k => hbd n b k)
  let f : ℕ → (ℕ → Bool) → ℝ := fun n b => ∑' k, β n k * σ b k
  have hfc : ∀ n, Continuous (f n) := by
    intro n
    refine continuous_tsum (fun k => ?_) (hsum n) (fun k b => hbd n b k)
    refine Continuous.mul continuous_const ?_
    exact (continuous_of_discreteTopology
      (f := fun c : Bool => if c then (1:ℝ) else -1)).comp (continuous_apply k)
  let F : ℕ → Set (ℕ → Bool) := fun N => ⋂ n, ⋂ (_ : N ≤ n), {b | |f n b| ≤ ε / 4}
  have hFc : ∀ N, IsClosed (F N) := by
    intro N
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le ((hfc n).abs) continuous_const
  have hFU : ⋃ N, F N = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    have := hy (σ b) (hσ b)
    rw [Metric.tendsto_atTop] at this
    obtain ⟨N, hN⟩ := this (ε / 4) (by positivity)
    refine Set.mem_iUnion.2 ⟨N, ?_⟩
    simp only [F, Set.mem_iInter, Set.mem_setOf_eq]
    intro n hn
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  obtain ⟨N, b₀, hb₀⟩ := nonempty_interior_of_iUnion_of_closed hFc hFU
  have hnhds : F N ∈ 𝓝 b₀ := mem_interior_iff_mem_nhds.1 hb₀
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨I, hI, t, ht, hIt⟩ := hnhds
  obtain ⟨p, hp⟩ : ∃ p, ∀ i ∈ I, i < p := by
    obtain ⟨M, hM⟩ := hI.bddAbove
    exact ⟨M + 1, fun i hi => Nat.lt_succ_of_le (hM hi)⟩
  have hcyl : ∀ b : ℕ → Bool, (∀ k < p, b k = b₀ k) → b ∈ F N := by
    intro b hb
    apply hIt
    intro i hi
    rw [hb i (hp i hi)]
    exact mem_of_mem_nhds (ht i)
  have hFN : ∀ b ∈ F N, ∀ n ≥ N, |f n b| ≤ ε / 4 := by
    intro b hb n hn
    simp only [F, Set.mem_iInter, Set.mem_setOf_eq] at hb
    exact hb n hn
  have htail : ∀ n ≥ N, ∑' k, |β n (k + p)| ≤ ε / 4 := by
    intro n hn
    let b₁ : ℕ → Bool := fun k => if k < p then b₀ k else decide (0 ≤ β n k)
    let b₂ : ℕ → Bool := fun k => if k < p then b₀ k else !decide (0 ≤ β n k)
    have h₁ : |f n b₁| ≤ ε / 4 := hFN b₁ (hcyl b₁ (fun k hk => by simp [b₁, hk])) n hn
    have h₂ : |f n b₂| ≤ ε / 4 := hFN b₂ (hcyl b₂ (fun k hk => by simp [b₂, hk])) n hn
    have hdiff : f n b₁ - f n b₂ = 2 * ∑' k, |β n (k + p)| := by
      simp only [f]
      rw [← (hsm n b₁).tsum_sub (hsm n b₂)]
      rw [← ((hsm n b₁).sub (hsm n b₂)).sum_add_tsum_nat_add p]
      have hz : ∑ i ∈ Finset.range p, (β n i * σ b₁ i - β n i * σ b₂ i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        simp [σ, b₁, b₂, hi]
      rw [hz, zero_add, ← tsum_mul_left]
      congr 1
      funext k
      have hk : ¬ (k + p < p) := by omega
      simp only [σ, b₁, b₂, hk, if_false]
      by_cases h0 : 0 ≤ β n (k + p)
      · simp [h0, abs_of_nonneg h0]
        ring
      · simp [h0, abs_of_neg (not_le.1 h0)]
        ring
    have h3 : f n b₁ - f n b₂ ≤ ε / 2 := by
      linarith [le_abs_self (f n b₁), neg_abs_le (f n b₂)]
    linarith
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.range p, |β n k|) atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.range p) (fun k _ => (hcoord k).abs)
    simpa using this
  rw [Metric.tendsto_atTop] at hhead
  obtain ⟨N', hN'⟩ := hhead (ε / 2) (by positivity)
  refine ⟨max N N', fun n hn => ?_⟩
  have hn1 : N ≤ n := le_of_max_le_left hn
  have hn2 : N' ≤ n := le_of_max_le_right hn
  have h1 := hN' n hn2
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at h1
  have h2 := htail n hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => abs_nonneg _))]
  rw [← (hsum n).sum_add_tsum_nat_add p]
  linarith

lemma tendsto_of_pt (φ : ℕ → W →L[ℝ] ℝ) (ψ : W →L[ℝ] ℝ)
    (h : ∀ x : W, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) :
    Tendsto (fun n => dist' (φ n) ψ) atTop (𝓝 0) := by
  set β : ℕ → ℕ → ℝ := fun n k => (1/2:ℝ)^k * (φ n (e k) - ψ (e k)) with hβ
  have habs : ∀ n k, |β n k| = (1/2:ℝ)^k * |φ n (e k) - ψ (e k)| := by
    intro n k
    simp only [hβ]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k)]
  have hsum : ∀ n, Summable (fun k => |β n k|) := by
    intro n
    simp only [habs]
    exact summable_d (φ n) ψ
  have hy : ∀ y : ℕ → ℝ, (∀ k, |y k| ≤ 1) →
      Tendsto (fun n => ∑' k, β n k * y k) atTop (𝓝 0) := by
    intro y hy1
    have hb : ∀ k, |(1/2:ℝ)^k * y k| ≤ 1 * (1/2:ℝ)^k := by
      intro k
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k), one_mul]
      calc (1/2:ℝ)^k * |y k| ≤ (1/2:ℝ)^k * 1 :=
            mul_le_mul_of_nonneg_left (hy1 k) (by positivity)
        _ = (1/2:ℝ)^k := mul_one _
    have hmem : Memℓp (fun k => (1/2:ℝ)^k * y k) 1 := by
      apply memℓp_gen
      simp only [ENNReal.toReal_one, Real.rpow_one]
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left 1)
      rw [Real.norm_eq_abs]
      exact hb k
    let xl : L1 := ⟨fun k => (1/2:ℝ)^k * y k, hmem⟩
    have hxW : xl ∈ W := ⟨1, fun k => hb k⟩
    let x : W := ⟨xl, hxW⟩
    have h1 := (h x).sub_const (ψ x)
    rw [sub_self] at h1
    refine h1.congr (fun n => ?_)
    have := ((rep (φ n) x).sub (rep ψ x)).tsum_eq
    rw [← this]
    congr 1
    funext k
    show (1/2:ℝ)^k * y k * φ n (e k) - (1/2:ℝ)^k * y k * ψ (e k) = β n k * y k
    simp only [hβ]
    ring
  have := schur β hsum hy
  refine this.congr (fun n => ?_)
  simp only [habs]
  rfl

lemma geom_mem (t : ℝ) (ht0 : 0 < t) (ht : t < 1/2) : Memℓp (fun k : ℕ => t ^ k) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have : Summable (fun k : ℕ => t ^ k) := summable_geometric_of_lt_one ht0.le (by linarith)
  exact this.congr (fun k => (abs_of_nonneg (pow_nonneg ht0.le k)).symm)

noncomputable def g (t : Set.Ioo (0:ℝ) (1/2)) : W :=
  ⟨⟨fun k => (t:ℝ) ^ k, geom_mem t t.2.1 t.2.2⟩, ⟨1, fun k => by
    show |(t:ℝ)^k| ≤ 1 * (1/2:ℝ)^k
    rw [one_mul, abs_of_nonneg (pow_nonneg t.2.1.le k)]
    exact pow_le_pow_left₀ t.2.1.le t.2.2.le k⟩⟩

lemma g_li : LinearIndependent ℝ g := by
  let c : W →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x => ((x : L1) : ℕ → ℝ)
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  let d : (ℕ → ℝ) →ₗ[ℝ] (Multiplicative ℕ → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Multiplicative.toAdd : Multiplicative ℕ → ℕ)
  have h0 := linearIndependent_monoidHom (Multiplicative ℕ) ℝ
  have hinj : Function.Injective
      (fun t : Set.Ioo (0:ℝ) (1/2) => powersHom ℝ (t:ℝ)) := by
    intro s t hst
    have := congrArg (fun f : Multiplicative ℕ →* ℝ => f (Multiplicative.ofAdd 1)) hst
    simp only [powersHom_apply, toAdd_ofAdd, pow_one] at this
    exact Subtype.ext this
  have h1 := h0.comp _ hinj
  have h2 : (d ∘ₗ c) ∘ g = (fun f : Multiplicative ℕ →* ℝ => (f : Multiplicative ℕ → ℝ)) ∘
      (fun t : Set.Ioo (0:ℝ) (1/2) => powersHom ℝ (t:ℝ)) := by
    funext t m
    simp [d, c, g]
    rfl
  apply LinearIndependent.of_comp (d ∘ₗ c)
  rw [h2]
  exact h1

lemma rank_W : Cardinal.aleph0 < Module.rank ℝ W := by
  have h := g_li.cardinal_le_rank
  rw [Cardinal.mk_Ioo_real (by norm_num)] at h
  exact Cardinal.aleph0_lt_continuum.trans_le h

end MO459901

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459901.main) := by
  intro h
  apply h MO459901.W MO459901.rank_W
  refine ⟨MO459901.dW, ?_⟩
  intro φ ψ
  constructor
  · intro hd x
    change Tendsto (fun n => MO459901.dist' (φ n) ψ) atTop (𝓝 0) at hd
    obtain ⟨C, hC⟩ := x.2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hd.const_mul C)
    rw [Real.norm_eq_abs]
    exact MO459901.pt_bound (φ n) ψ x C hC
  · intro hx
    exact MO459901.tendsto_of_pt φ ψ hx

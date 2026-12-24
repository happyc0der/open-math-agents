import Mathlib

namespace OMA.S_arxiv_2501_12623

universe u

open AlgebraicGeometry

/-- The open complement `U = 𝔸ⁿ_k \ V` of the zero locus `V` of the equations, as an open subset
of `Spec k[x_1, ..., x_n]`. -/
noncomputable def complementOpen {k : Type u} [Field k] {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) k) :
    (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (Set.range equations))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The rank of a finitely generated `ℤ_ℓ`-module `M`, read off from its additive group as
`dim (M/ℓM) - dim M[ℓ]` over `𝔽_ℓ` via cardinalities: for `M ≅ ℤ_ℓ^b ⊕ T` with `T` finite this is
`b = dim (M ⊗ ℚ_ℓ)`. Mathlib's `ℓ`-adic cohomology groups carry no `ℤ_ℓ`-module structure. -/
noncomputable def ellAdicRank (ℓ : ℕ) (M : Type*) [AddCommGroup M] : ℕ :=
  Nat.log ℓ (Nat.card (M ⧸ (nsmulAddMonoidHom ℓ : M →+ M).range)) -
    Nat.log ℓ (Nat.card (nsmulAddMonoidHom ℓ : M →+ M).ker)

open scoped Classical in
/-- The total compactly supported Betti number `B_c(V, ℓ) = ∑ᵢ dim Hⁱ_c(V, ℚ_ℓ)` of the zero locus
`V ⊂ 𝔸ⁿ_k` of the equations. Mathlib has `ℓ`-adic cohomology (`Scheme.EllAdicCohomology`,
pro-étale, `ℤ_ℓ` coefficients) but no compact supports, so we use that for `V ≠ 𝔸ⁿ` the excision
sequence of `𝔸ⁿ = U ⊔ V` and Poincaré duality on the smooth `n`-dimensional `U` give
`B_c(V, ℓ) = ∑_{1 ≤ j ≤ 2n} dim Hʲ(U, ℚ_ℓ)`; `B_c(𝔸ⁿ, ℓ) = 1`, and `V = 𝔸ⁿ` exactly when every
equation is zero. -/
noncomputable def compactBettiSum (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) k) : ℕ :=
  if ∀ j, equations j = 0 then 1 else
    ∑ i ∈ Finset.Icc 1 (2 * n),
      ellAdicRank ℓ ((complementOpen equations : Scheme.{u}).EllAdicCohomology ℓ i)

/-- Question 1.2.1 of Wan and Zhang (arXiv 2501.12623): for `1 ≤ r ≤ (n + 1)/2`,
`B_c(n, r; d) = C(n-1, r-1) dⁿ + o(dⁿ)` as `d → ∞`, where `B_c(n, r; d)` is the supremum of
`compactBettiSum` over algebraically closed `k`, primes `ℓ ≠ char k` and `r` equations of degree at
most `d`; written as upper and lower bounds with slack `ε` for all large `d`. Corrected: the earlier
main was the paper's proved bound (Theorem 1.1.2 with Remark (b)) restated for zeta functions, not
this open question, and zeta total degrees can be smaller than Betti sums by cancellation, so the
point-count definitions were replaced by `ℓ`-adic Betti numbers. -/
theorem main :
    ∀ n r : ℕ, 0 < n → 0 < r → 2 * r ≤ n + 1 →
      ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
        (∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
          ∀ equations : Fin r → MvPolynomial (Fin n) k,
            (∀ j, (equations j).totalDegree ≤ d) →
            (compactBettiSum k ℓ equations : ℝ) ≤
              ((n - 1).choose (r - 1) + ε) * (d : ℝ) ^ n) ∧
        (∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (ℓ : ℕ) (_ : Fact ℓ.Prime),
          (ℓ : k) ≠ 0 ∧ ∃ equations : Fin r → MvPolynomial (Fin n) k,
            (∀ j, (equations j).totalDegree ≤ d) ∧
            ((n - 1).choose (r - 1) - ε) * (d : ℝ) ^ n ≤ (compactBettiSum k ℓ equations : ℝ)) := by
  sorry

end OMA.S_arxiv_2501_12623

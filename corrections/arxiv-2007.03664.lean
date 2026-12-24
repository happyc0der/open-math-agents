import Mathlib

/-!
# Parity of coefficients of classical mock theta functions (Conjecture 1.2)

Source: https://arxiv.org/abs/2007.03664
Credit: Sudharsan Rajendiran

L. Wang, Parity of coefficients of mock theta functions (arXiv:2007.03664). A power series `g` with
integer coefficients `c(g; n)` is of parity type `(a, 1 - a)` if `c(g; n)` is even with probability
`a` for `n ≥ 0`, i.e. `#{0 ≤ n ≤ N : c(g; n) even} / (N + 1) → a` (Definition 1.1 of the paper).
Conjecture 1.2 of the paper states that the 19 classical mock theta functions
`μ(q)` (order 2), `f(q)`, `φ(q)`, `χ(q)` (order 3), `φ₀(q)`, `φ₁(q)`, `χ₀(q)`, `χ₁(q)` (order 5),
`φ(q)`, `ψ(q)`, `γ(q)` (order 6), `F₀(q)`, `F₁(q)`, `F₂(q)` (order 7), `S₀(q)`, `S₁(q)`, `U₀(q)`
(order 8), `X(q)`, `χ(q)` (order 10) are of parity type `(1/2, 1/2)`, and that the 4 functions
`f₀(q)`, `f₁(q)` (order 5), `2μ(q)` and `λ(q)` (order 6) are of parity type `(3/4, 1/4)`.
The theorem `main` states all 23 claims. Each function is the Eulerian `q`-series of Sections 3-9
of the paper (recalled in its docstring below); `2μ(q)` is twice the corrected convergent series
that the paper gives for the sixth-order `μ(q)`, some of whose coefficients are half-integers.

Correction: the previously merged `main` asserted only the two conjuncts for `f₀` and `f₁`, a
strictly weaker claim than the source conjecture, of which a proof does not settle the problem.
Its reasons for dropping the other 21 functions do not hold: omitting `f(q)` because it contains
the open parity problem for `p(n)` changes the problem, and the sixth-order `μ(q)` and `λ(q)` are
given in the paper by formally convergent series. `main` now states all 23 conjuncts of
Conjecture 1.2; `mockCoeff`, `f0`, `f1` and `ParityType` are unchanged.

Conventions: the series are taken in `PowerSeries ℚ`, with the `q`-Pochhammer symbols
`(q^b; q^m)_n` (`poch`) and `(-q^b; q^m)_n` (`negPoch`). In every series below the `n`-th summand
is divisible by `q^n`, so the coefficient of `q^N` only involves the summands with index at most
`N`, and we truncate the sum there. Evenness of a rational coefficient `c` means `c = 2 m` for an
integer `m` (all coefficients used in `main` are integers).
-/

namespace OMA.S_arxiv_2007_03664

open PowerSeries

/-- The `N`-th coefficient of `∑_k q^{e k} / (-q; q)_k`, truncated to `k ≤ N` (exact when `e k ≥ k`). -/
noncomputable def mockCoeff (e : ℕ → ℕ) (N : ℕ) : ℚ :=
  coeff N (∑ k ∈ Finset.range (N + 1),
    (X : PowerSeries ℚ) ^ e k * (∏ j ∈ Finset.Icc 1 k, (1 + (X : PowerSeries ℚ) ^ j))⁻¹)

/-- Coefficients of the fifth-order mock theta function `f₀(q) = ∑ q^{n²} / (-q; q)_n`. -/
noncomputable def f0 (N : ℕ) : ℚ := mockCoeff (fun k => k ^ 2) N

/-- Coefficients of the fifth-order mock theta function `f₁(q) = ∑ q^{n² + n} / (-q; q)_n`. -/
noncomputable def f1 (N : ℕ) : ℚ := mockCoeff (fun k => k ^ 2 + k) N

open Classical in
/-- `c` has parity type `(a, 1 - a)`: the proportion of `0 ≤ n ≤ N` with `c n` even tends to `a`. -/
def ParityType (c : ℕ → ℚ) (a : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card : ℝ) /
      ((N : ℝ) + 1)))
    Filter.atTop (nhds a)

/-- The `q`-Pochhammer symbol `(q^b; q^m)_n = ∏_{j < n} (1 - q^{b + m j})` in `PowerSeries ℚ`. -/
noncomputable def poch (b m n : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range n, (1 - (X : PowerSeries ℚ) ^ (b + m * j))

/-- The `q`-Pochhammer symbol `(-q^b; q^m)_n = ∏_{j < n} (1 + q^{b + m j})` in `PowerSeries ℚ`. -/
noncomputable def negPoch (b m n : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range n, (1 + (X : PowerSeries ℚ) ^ (b + m * j))

/-- The `N`-th coefficient of the `q`-series `∑_{n ≥ n₀} t n`, computed from the summands with
`n₀ ≤ n ≤ N`; this is the coefficient of the full series because every summand `t n` used below
is divisible by `q^n`. -/
noncomputable def serCoeff (n₀ : ℕ) (t : ℕ → PowerSeries ℚ) (N : ℕ) : ℚ :=
  coeff N (∑ n ∈ Finset.Icc n₀ N, t n)

/-- Order 2: `μ(q) = ∑_{n ≥ 0} (-1)^n q^{n²} (q; q²)_n / (-q²; q²)_n²`. -/
noncomputable def mu_2 : ℕ → ℚ :=
  serCoeff 0 fun n => (-1) ^ n * X ^ (n ^ 2) * poch 1 2 n * (negPoch 2 2 n ^ 2)⁻¹

/-- Order 3: `f(q) = ∑_{n ≥ 0} q^{n²} / (-q; q)_n²`. -/
noncomputable def f_3 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * (negPoch 1 1 n ^ 2)⁻¹

/-- Order 3: `φ(q) = ∑_{n ≥ 0} q^{n²} / (-q²; q²)_n`. -/
noncomputable def phi_3 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * (negPoch 2 2 n)⁻¹

/-- Order 3: `χ(q) = ∑_{n ≥ 0} q^{n²} (-q; q)_n / (-q³; q³)_n`. -/
noncomputable def chi_3 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * negPoch 1 1 n * (negPoch 3 3 n)⁻¹

/-- Order 5: `φ₀(q) = ∑_{n ≥ 0} q^{n²} (-q; q²)_n`. -/
noncomputable def phi0_5 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * negPoch 1 2 n

/-- Order 5: `φ₁(q) = ∑_{n ≥ 0} q^{(n + 1)²} (-q; q²)_n`. -/
noncomputable def phi1_5 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ ((n + 1) ^ 2) * negPoch 1 2 n

/-- Order 5: `χ₀(q) = ∑_{n ≥ 0} q^n / (q^{n + 1}; q)_n`. -/
noncomputable def chi0_5 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ n * (poch (n + 1) 1 n)⁻¹

/-- Order 5: `χ₁(q) = ∑_{n ≥ 0} q^n / (q^{n + 1}; q)_{n + 1}`. -/
noncomputable def chi1_5 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ n * (poch (n + 1) 1 (n + 1))⁻¹

/-- Order 6: `φ(q) = ∑_{n ≥ 0} (-1)^n q^{n²} (q; q²)_n / (-q; q)_{2n}`. -/
noncomputable def phi_6 : ℕ → ℚ :=
  serCoeff 0 fun n => (-1) ^ n * X ^ (n ^ 2) * poch 1 2 n * (negPoch 1 1 (2 * n))⁻¹

/-- Order 6: `ψ(q) = ∑_{n ≥ 0} (-1)^n q^{(n + 1)²} (q; q²)_n / (-q; q)_{2n + 1}`. -/
noncomputable def psi_6 : ℕ → ℚ :=
  serCoeff 0 fun n => (-1) ^ n * X ^ ((n + 1) ^ 2) * poch 1 2 n * (negPoch 1 1 (2 * n + 1))⁻¹

/-- Order 6: `γ(q) = ∑_{n ≥ 0} q^{n²} (q; q)_n / (q³; q³)_n`. -/
noncomputable def gamma_6 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * poch 1 1 n * (poch 3 3 n)⁻¹

/-- Order 7: `F₀(q) = ∑_{n ≥ 0} q^{n²} / (q^{n + 1}; q)_n`. -/
noncomputable def F0_7 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * (poch (n + 1) 1 n)⁻¹

/-- Order 7: `F₁(q) = ∑_{n ≥ 1} q^{n²} / (q^n; q)_n`. -/
noncomputable def F1_7 : ℕ → ℚ :=
  serCoeff 1 fun n => X ^ (n ^ 2) * (poch n 1 n)⁻¹

/-- Order 7: `F₂(q) = ∑_{n ≥ 0} q^{n² + n} / (q^{n + 1}; q)_{n + 1}`. -/
noncomputable def F2_7 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2 + n) * (poch (n + 1) 1 (n + 1))⁻¹

/-- Order 8: `S₀(q) = ∑_{n ≥ 0} q^{n²} (-q; q²)_n / (-q²; q²)_n`. -/
noncomputable def S0_8 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * negPoch 1 2 n * (negPoch 2 2 n)⁻¹

/-- Order 8: `S₁(q) = ∑_{n ≥ 0} q^{n (n + 2)} (-q; q²)_n / (-q²; q²)_n`. -/
noncomputable def S1_8 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n * (n + 2)) * negPoch 1 2 n * (negPoch 2 2 n)⁻¹

/-- Order 8: `U₀(q) = ∑_{n ≥ 0} q^{n²} (-q; q²)_n / (-q⁴; q⁴)_n`. -/
noncomputable def U0_8 : ℕ → ℚ :=
  serCoeff 0 fun n => X ^ (n ^ 2) * negPoch 1 2 n * (negPoch 4 4 n)⁻¹

/-- Order 10: `X(q) = ∑_{n ≥ 0} (-1)^n q^{n²} / (-q; q)_{2n}`. -/
noncomputable def X_10 : ℕ → ℚ :=
  serCoeff 0 fun n => (-1) ^ n * X ^ (n ^ 2) * (negPoch 1 1 (2 * n))⁻¹

/-- Order 10: `χ(q) = ∑_{n ≥ 1} (-1)^{n - 1} q^{n²} / (-q; q)_{2n - 1}`. -/
noncomputable def chi_10 : ℕ → ℚ :=
  serCoeff 1 fun n => (-1) ^ (n - 1) * X ^ (n ^ 2) * (negPoch 1 1 (2 * n - 1))⁻¹

/-- Order 6: `λ(q) = ∑_{n ≥ 0} (-1)^n q^n (q; q²)_n / (-q; q)_n`. -/
noncomputable def lambda_6 : ℕ → ℚ :=
  serCoeff 0 fun n => (-1) ^ n * X ^ n * poch 1 2 n * (negPoch 1 1 n)⁻¹

/-- Order 6, in the corrected convergent form given in the source:
`μ(q) = 1/2 + (1/2) ∑_{n ≥ 0} (-1)^n q^{n + 1} (1 + q^n) (q; q²)_n / (-q; q)_{n + 1}`.
Some of its coefficients are half-integers (see (6.30) of the source), so Conjecture 1.2 is
about `2μ(q)`. -/
noncomputable def mu_6 (N : ℕ) : ℚ :=
  coeff N ((1 / 2 : ℚ) • (1 + ∑ n ∈ Finset.range (N + 1),
    (-1) ^ n * X ^ (n + 1) * (1 + X ^ n) * poch 1 2 n * (negPoch 1 1 (n + 1))⁻¹))

theorem main :
    (ParityType mu_2 (1 / 2) ∧ ParityType f_3 (1 / 2) ∧ ParityType phi_3 (1 / 2) ∧
      ParityType chi_3 (1 / 2) ∧ ParityType phi0_5 (1 / 2) ∧ ParityType phi1_5 (1 / 2) ∧
      ParityType chi0_5 (1 / 2) ∧ ParityType chi1_5 (1 / 2) ∧ ParityType phi_6 (1 / 2) ∧
      ParityType psi_6 (1 / 2) ∧ ParityType gamma_6 (1 / 2) ∧ ParityType F0_7 (1 / 2) ∧
      ParityType F1_7 (1 / 2) ∧ ParityType F2_7 (1 / 2) ∧ ParityType S0_8 (1 / 2) ∧
      ParityType S1_8 (1 / 2) ∧ ParityType U0_8 (1 / 2) ∧ ParityType X_10 (1 / 2) ∧
      ParityType chi_10 (1 / 2)) ∧
    (ParityType f0 (3 / 4) ∧ ParityType f1 (3 / 4) ∧ ParityType (fun n => 2 * mu_6 n) (3 / 4) ∧
      ParityType lambda_6 (3 / 4)) := by
  sorry

end OMA.S_arxiv_2007_03664

import Mathlib

namespace OMA.S_arxiv_2007_15349

open Polynomial

variable {α : Type*} [Fintype α]

/-- The rank of a finite matroid, as a natural number. -/
noncomputable def rank (M : Matroid α) : ℕ := M.eRank.toNat

/-- The rank of a set `X` in a finite matroid, as a natural number. -/
noncomputable def setRank (M : Matroid α) (X : Set α) : ℕ := (M.eRk X).toNat

/-- The ground set of `M`, as a finset. -/
noncomputable def ground (M : Matroid α) : Finset α := M.E.toFinite.toFinset

/-- The flats of `M`, as finsets. -/
noncomputable def flats (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (ground M).powerset.filter (fun F : Finset α => M.IsFlat (F : Set α))

/-- The flats of `M` other than the least flat `M.loops`, the closure of the empty set;
equivalently, the flats of positive rank. -/
noncomputable def upperFlats (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (flats M).filter (fun F : Finset α => (F : Set α) ≠ M.loops)

/-- The characteristic polynomial `χ_M(t) = ∑ (-1)^|A| t^(rk M - rk A)`, summed over the
subsets `A` of the ground set containing no loop. By Whitney's theorem this equals
`∑ μ(cl ∅, F) t^(rk M - rk F)` over the lattice of flats, the characteristic polynomial used in
the source; for a loopless matroid it is the usual subset expansion. -/
noncomputable def charPoly (M : Matroid α) : ℤ[X] := by
  classical
  exact ∑ A ∈ (ground M).powerset.filter (fun A : Finset α => Disjoint (A : Set α) M.loops),
    monomial (rank M - setRank M A) ((-1 : ℤ) ^ A.card)

/-- The part of a polynomial `p` of degree `< d / 2`. -/
noncomputable def lowerHalf (d : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ (Finset.range d).filter (fun i => 2 * i < d), monomial i (p.coeff i)

/-- Fuel-bounded recursion for the Kazhdan–Lusztig polynomial. For a flat `F`, the localization
`M_F` is the restriction `M.restrict F` and the contraction `M^F` is `M.contract F`. When
`rk M > 0`, separating the term of the least flat (for which `χ = 1` and `M^F` has the lattice of
flats of `M`) in `t^(rk M) P_M(1/t) = ∑_F χ_{M_F}(t) P_{M^F}(t)` gives
`t^(rk M) P_M(1/t) - P_M(t) = R(t)` with `R = ∑_{F ≠ cl ∅} χ_{M_F} P_{M^F}`. Since
`deg P_M < rk M / 2`, the polynomial `t^(rk M) P_M(1/t)` has only terms of degree `> rk M / 2`,
so `P_M` is minus the part of `R` of degree `< rk M / 2`. Each contraction by a flat of positive
rank lowers the rank, so fuel equal to the rank suffices. -/
noncomputable def klAux : ℕ → Matroid α → ℤ[X]
  | 0, _ => 1
  | fuel + 1, M =>
    if rank M = 0 then 1 else
      -lowerHalf (rank M) (∑ F ∈ upperFlats M,
        charPoly (M.restrict (F : Set α)) * klAux fuel (M.contract (F : Set α)))

/-- The Kazhdan–Lusztig polynomial `P_M` of Elias, Proudfoot and Wakefield. -/
noncomputable def kl (M : Matroid α) : ℤ[X] := klAux (rank M) M

/-- Fuel-bounded recursion for the inverse Kazhdan–Lusztig polynomial: `Q_M = 1` if `rk M = 0`,
and otherwise `Q_M = - ∑_{F ≠ cl ∅} (-1)^(rk F) P_{M_F} Q_{M^F}`, which is the identity
`∑_F (-1)^(rk F) P_{M_F}(t) Q_{M^F}(t) = 0` with the term of the least flat separated
(equation (5) of the source). -/
noncomputable def invKLAux : ℕ → Matroid α → ℤ[X]
  | 0, _ => 1
  | fuel + 1, M =>
    if rank M = 0 then 1 else
      -∑ F ∈ upperFlats M, C ((-1 : ℤ) ^ setRank M (F : Set α)) *
        kl (M.restrict (F : Set α)) * invKLAux fuel (M.contract (F : Set α))

/-- The inverse Kazhdan–Lusztig polynomial `Q_M` of Gao and Xie. -/
noncomputable def invKL (M : Matroid α) : ℤ[X] := invKLAux (rank M) M

/--
Alice L. L. Gao and Matthew H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial of a matroid*,
arXiv:2007.15349v1, Conjecture 4.1 and the log-concavity part of Conjecture 4.2
(https://arxiv.org/abs/2007.15349).

For every matroid `M` (every finite matroid is isomorphic to one on a subset of some `Fin n`),
the coefficients of the inverse Kazhdan–Lusztig polynomial `Q_M(t)` are nonnegative and form a
log-concave sequence.

Correction: the previous statement asserted only the closed form of Theorem 3.3 for the uniform
matroids `U_{m,d}` and its log-concavity (Proposition 4.3, which the paper proves), not the
conjecture for every matroid that the source poses; `P_M` and `Q_M` are now defined for an
arbitrary finite matroid by the recursions over its lattice of flats, and `main` asserts
nonnegativity and log-concavity of the coefficients of `Q_M` for all of them. The
no-internal-zeros part of Conjecture 4.2 is not asked by the source question and is not included.
-/
theorem main : ∀ (n : ℕ) (M : Matroid (Fin n)),
    (∀ i, 0 ≤ (invKL M).coeff i) ∧
      ∀ i, (invKL M).coeff i * (invKL M).coeff (i + 2) ≤ (invKL M).coeff (i + 1) ^ 2 := by
  sorry

end OMA.S_arxiv_2007_15349

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_arxiv_2501_07319

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Support (n : ℕ) := Finset (Fin n)

noncomputable def edgeIdeal {n : ℕ} (K : Type) [Field K] (G : SimpleGraph (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ u v : Fin n, G.Adj u v ∧ f = MvPolynomial.X u * MvPolynomial.X v}

def KoszulFace {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (S : Support n) : Prop :=
  (∀ j ∈ S, 0 < a j) ∧
    MvPolynomial.monomial (a - ∑ j ∈ S, Finsupp.single j 1) (1 : K) ∈ J

def IsKoszulChain {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ)
    (z : Support n → K) : Prop :=
  ∀ S, z S ≠ 0 → S.card = i ∧ KoszulFace J a S

/-- The Koszul boundary in one multidegree, with the vertex order fixing signs. -/
def boundary {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) : K :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    (-1 : K) ^ (S.filter (fun v => v < j)).card * z (insert j S)

def HasKoszulHomology {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ) : Prop :=
  ∃ z : Support n → K, IsKoszulChain J a i z ∧ (∀ S, boundary z S = 0) ∧
    ¬ ∃ w : Support n → K, IsKoszulChain J a (i + 1) w ∧ (∀ S, boundary w S = z S)

noncomputable def shiftIdeal {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (i : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ a : Exponent n, HasKoszulHomology J a i ∧
    f = MvPolynomial.monomial a (1 : K)}

/-- A monomial ideal `J` has a linear resolution: for some degree `d`, every nonzero
multigraded Betti number `β_{i,a}(J)`, which for a monomial ideal is detected by
`HasKoszulHomology J a i`, sits in total degree `i + d`. For `J ≠ 0` the case `i = 0` forces
`J` to be generated in degree `d`; the zero ideal qualifies, so a vanishing `HS_i` counts as
linear. -/
def HasLinearResolution {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ d : ℕ, ∀ (i : ℕ) (a : Exponent n), HasKoszulHomology J a i → ∑ j, a j = i + d

/-- Conjecture B of the paper (Conjecture 4.1): if the edge ideal `I(G)` of a finite simple
graph has a linear resolution, then for every `i ≥ 0` the homological shift ideal
`HS_i(I(G)^k)` has a linear resolution for all `k ≫ 0`. Correction: the merged statement was
the paper's Conjecture A (the inclusions `Ass HS_i(I(G)^k) ⊆ Ass HS_i(I(G)^(k+1))` for
`k ≥ max(1, i)`), a different conjecture of the same paper, while the abstract and the problem
text pose Conjecture B; main now states Conjecture B, through the new predicate
`HasLinearResolution` on the existing Koszul encoding of multigraded Betti numbers, and the
definition `associatedToQuotient`, no longer used, was removed. -/
theorem main :
    ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)),
      HasLinearResolution (edgeIdeal K G) →
      ∀ i : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        HasLinearResolution (shiftIdeal ((edgeIdeal K G) ^ k) i) := by
  sorry

end OMA.S_arxiv_2501_07319

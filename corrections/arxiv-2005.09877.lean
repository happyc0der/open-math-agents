import Mathlib

/-!
# Near-rectangular λ: V_n(λ) ⊗ V_n(μ) and V_n(λ)^* ⊗ V_n(μ) have the same multiplicities

Maxime Pelletier and Nicolas Ressayre, *Some unexpected properties of
Littlewood-Richardson coefficients*, Conjecture 1.
https://arxiv.org/abs/2005.09877

Let n ≥ 2 and let Λ_n be the set of partitions with at most n parts. For λ, μ, ν in Λ_n the
Littlewood–Richardson coefficient c^ν_{λμ} is the multiplicity of V_n(ν) in V_n(λ) ⊗ V_n(μ).
A partition λ in Λ_n is near-rectangular if λ_2 = ⋯ = λ_{n-1}, and
λ* = (λ_1 - λ_n, λ_1 - λ_{n-1}, …, λ_1 - λ_2, 0), so that V_n(λ*) is V_n(λ)^* tensored with a
power of the determinant. Conjecture 1: if λ is near-rectangular then for every c in ℕ the
number of ν in Λ_n with c^ν_{λμ} = c equals the number of ν in Λ_n with c^ν_{λ*μ} = c; that
is, the multisets of multiplicities of the two tensor products coincide.

Conventions. A partition in Λ_n is an antitone map `Fin n → ℕ`; index i stands for the part
λ_{i+1}. The coefficient c^ν_{λμ} is defined by the hive model that the paper reviews in its
Section 3 (Theorem 8 there, due to Knutson and Tao): it is the number of integer hives with
boundary λ, μ, ν, see `IsHive`. The counts in `main` are `Set.encard`; for c = 0 both sides
are infinite, as they are in the paper.

Status. Version 3 of the paper records that Darij Grinberg proved Conjecture 1
(arXiv:2008.06128, Combinatorial Theory 1 (2021), no. 16).

Correction. The previously merged `main` was Proposition 9 of the paper, the n = 3 interval
formula for c^ν_{λμ} when λ_3 = μ_3 = 0, which the paper calls well known; it had no
near-rectangular hypothesis, no dual partition λ*, no general n and no comparison of
multiplicities, so it did not state the problem. `main` now states Conjecture 1 for every
n ≥ 2, and `lrCoefficient` now counts hives of every size n instead of the one interior label
of a size-3 hive.
-/

namespace OMA.S_arxiv_2005_09877

/-- The sum a_1 + ⋯ + a_j of the first `j` parts of `a`, as an integer (it is |a| once
j ≥ n). -/
def partialSum {n : ℕ} (a : Fin n → ℕ) (j : ℕ) : ℤ :=
  ∑ k : Fin n, if (k : ℕ) < j then (a k : ℤ) else 0

/-- `h` is an integer hive of size `n` with boundary `λ`, `μ`, `ν` (Figures 1 and 2 of the
paper). The vertex (i, j), i + j ≤ n, of the triangular array lies i steps along the bottom edge
and j steps along the left edge, so (0, 0) is the bottom-left corner, (n, 0) the bottom-right
corner and (0, n) the top. The left edge is labelled 0, λ_1, λ_1 + λ_2, …, |λ| from bottom to
top, the bottom edge 0, ν_1, ν_1 + ν_2, …, |ν| from left to right, and the vertex (i, n - i) of
the right edge |λ| + μ_1 + ⋯ + μ_i. The last condition lists the 3 n (n - 1) / 2 unit rhombi, one
family per orientation: on each, the sum of the labels at the two obtuse vertices (the ends of
the shared edge of its two triangles) is at least the sum at the two acute vertices. Labels off
the triangle are set to 0, so each hive is one function. -/
def IsHive (n : ℕ) (lam mu nu : Fin n → ℕ) (h : ℕ → ℕ → ℤ) : Prop :=
  (∀ j, j ≤ n → h 0 j = partialSum lam j) ∧
  (∀ i, i ≤ n → h i 0 = partialSum nu i) ∧
  (∀ i, i ≤ n → h i (n - i) = partialSum lam n + partialSum mu i) ∧
  (∀ i j, n < i + j → h i j = 0) ∧
  (∀ i j, i + j + 2 ≤ n →
    h i j + h (i + 1) (j + 1) ≤ h (i + 1) j + h i (j + 1) ∧
    h i (j + 1) + h (i + 2) j ≤ h (i + 1) j + h (i + 1) (j + 1) ∧
    h (i + 1) j + h i (j + 2) ≤ h i (j + 1) + h (i + 1) (j + 1))

/-- The Littlewood–Richardson coefficient c^ν_{λμ} of GL_n: the number of integer hives with
boundary λ, μ, ν (Knutson–Tao; Theorem 8 of the paper). The set is finite: taking the rows
j = 1, 2, … in turn and each row from left to right, every interior label is bounded above and
below by rhombus inequalities in terms of labels already fixed. It is empty unless
|ν| = |λ| + |μ|, since the corner (n, 0) is labelled both |ν| and |λ| + |μ|. -/
noncomputable def lrCoefficient (n : ℕ) (lam mu nu : Fin n → ℕ) : ℕ :=
  {h : ℕ → ℕ → ℤ | IsHive n lam mu nu h}.ncard

/-- The partition λ* = (λ_1 - λ_n, λ_1 - λ_{n-1}, …, λ_1 - λ_2, 0); with 0-based indices, part
`i` of λ* is `lam 0 - lam (n - 1 - i)`. -/
def dualPartition {n : ℕ} (lam : Fin n → ℕ) : Fin n → ℕ :=
  fun i => lam ⟨0, i.pos⟩ - lam i.rev

/-- λ is near-rectangular: λ_2 = ⋯ = λ_{n-1}, that is, the parts with 0-based index between 1
and n - 2 are all equal. -/
def IsNearRectangular {n : ℕ} (lam : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) + 2 ≤ n → 1 ≤ (j : ℕ) → (j : ℕ) + 2 ≤ n →
    lam i = lam j

/-- Conjecture 1 of Pelletier and Ressayre: for n ≥ 2, partitions λ, μ with at most n parts,
λ near-rectangular, and every c in ℕ, the number of partitions ν with at most n parts such that
c^ν_{λμ} = c equals the number of those with c^ν_{λ*μ} = c. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      IsNearRectangular lam → ∀ c : ℕ,
      {nu : Fin n → ℕ | Antitone nu ∧ lrCoefficient n lam mu nu = c}.encard =
        {nu : Fin n → ℕ | Antitone nu ∧
          lrCoefficient n (dualPartition lam) mu nu = c}.encard := by
  sorry

end OMA.S_arxiv_2005_09877

import Mathlib

/-!
# Is the integer-programming proximity bound exactly Δ - 1 for every number m ≥ 3 of rows?

Source: Stefan Kuhlmann and Luze Xu, Sharp Proximity Bounds for Integer Programs with Few Rows,
arXiv:2611.14052v1 (10 Nov 2026), Section 1. https://arxiv.org/abs/2611.14052

## The setting of the paper

For A ∈ ℤ^{m×n} of full row rank, b ∈ ℤ^m and c ∈ ℝ^n the paper considers

  (LP)  LP(A,b,c) = max {cᵀx : Ax = b, x ∈ ℝ^n_{≥0}},
  (IP)  IP(A,b,c) = max {cᵀz : Az = b, z ∈ ℤ^n_{≥0}}.

In the words of the paper (notation lightly adapted): Assume that (IP) attains a finite optimum,
which implies that (LP) has optimal vertex solutions. For a column submatrix A_I with column
indices in I, put Δ(A) = max_{|I|=m} |det A_I| and gcd(A) = gcd{|det A_I| : |I| = m}. We assume
gcd(A) = 1 throughout the paper. For a fixed instance (A,b,c), let V*(A,b,c) be the set of
optimal LP vertices and Z*(A,b,c) the set of optimal integer solutions, and put
π^∞(A,b,c) = max_{x* ∈ V*(A,b,c)} min_{z* ∈ Z*(A,b,c)} ‖z* - x*‖_∞. For positive integers m and
Δ, π^∞(m,Δ) = sup_{A,b,c} π^∞(A,b,c), where the supremum ranges over all n ≥ m, all matrices
A ∈ ℤ^{m×n} of full row rank with gcd(A) = 1 and Δ(A) = Δ, and all b ∈ ℤ^m, c ∈ ℝ^n for which
(IP) is feasible and attains a finite optimum.

## What is known (as reported in the paper)

* Δ - 1 ≤ π^∞(m,Δ) ≤ ((4(m+Δ-1)+2)/9)Δ for all m and Δ. The lower bound is Corollary 3: an
  instance whose unique LP optimum x* and unique integer optimum z* satisfy
  z* - x* = (1 - 1/Δ) r with ‖r‖_∞ = Δ.
* For every m: π^∞(m,1) = 0, and π^∞(m,2) = 1 (Celaya, Kuhlmann, Paat and Weismantel,
  Theorem 6).
* π^∞(1,Δ) = Δ - 1 (Corollary 1) and π^∞(2,Δ) = Δ - 1 (Theorem 1) for every Δ.
* The paper: it is open whether π^∞(m,Δ) depends on m; the few known tight bounds suggest that
  it does not, and computer enumerations (Köppe, Reyes Rivas and Xu) confirmed that the lower
  bound is tight for bounded feasible regions when (m,Δ) = (2,3), (2,4), (2,5), (3,3).

## The problem and the direction of main

The question (as posed on Left to Solve from this paper): let A be an integer m×n matrix of full
row rank whose maximal minors have gcd 1 and largest absolute value Δ, and take any b, c such that
(LP) has an optimal vertex x* and (IP) has an optimum. Is it true, for every m ≥ 3 and every
Δ ≥ 2, that some integer optimum z* satisfies ‖x* - z*‖_∞ ≤ Δ - 1? By the known lower bound this
asks whether π^∞(m,Δ) = Δ - 1 for all m ≥ 3 and Δ ≥ 2 (the case Δ = 2 is already known).

`main` asserts the answer the paper's evidence suggests, yes: the upper bound
π^∞(m,Δ) ≤ Δ - 1 for all m ≥ 3 and Δ ≥ 2. A disproof of `main`, that is an instance with m ≥ 3
and an optimal LP vertex at ∞-distance more than Δ(A) - 1 from every optimal integer solution,
answers no.

## Modelling choices

* A : Matrix (Fin m) (Fin n) ℤ, b : Fin m → ℤ, c : Fin n → ℝ with m n : ℕ; n is arbitrary
  (full row rank forces n ≥ m).
* Full row rank: the rank of A read over ℝ equals m. (This also follows from gcd(A) = 1.)
* Maximal minors: an m×m column submatrix is A.submatrix id f for an embedding
  f : Fin m ↪ Fin n (columns f 0, ..., f (m-1) in this order). Reordering columns only changes
  the sign of the determinant, so the maximum of the absolute values and the gcd taken over
  embeddings are the paper's Δ(A) and gcd(A) taken over column sets I with |I| = m. Δ(A) is a
  Finset.sup of natAbs (in ℕ); gcd(A) is Finset.gcd in ℤ, which is normalized (nonnegative).
* The supremum defining π^∞(m,Δ) is unfolded: main quantifies over all admissible A, b, c with
  3 ≤ m and 2 ≤ Δ(A), and over all optimal LP vertices x*.
* (LP): the feasible region is the set of x : Fin n → ℝ with A x = b and x ≥ 0 (A and b cast to
  ℝ); a vertex is an extreme point (Set.extremePoints ℝ); x is an optimal vertex if moreover
  c ⬝ᵥ y ≤ c ⬝ᵥ x for every feasible y.
* (IP): a feasible point is z : Fin n → ℤ with A z = b over ℤ and z ≥ 0; z is optimal if
  c ⬝ᵥ w ≤ c ⬝ᵥ z (computed in ℝ) for every feasible w. (IP) attains a finite optimum means
  that an optimal z exists.
* ‖x* - z*‖_∞ ≤ Δ - 1 is written coordinatewise: |x*_j - z*_j| ≤ Δ(A) - 1 for every j.
* Max and min: a supremum is at most Δ - 1 iff every term is, and the minimum over Z* is
  attained (only finitely many integer points lie within a given ∞-distance of x*). So
  π^∞(m,Δ) ≤ Δ - 1 says exactly: for every admissible instance and every optimal LP vertex x*
  some optimal integer solution z* has ‖x* - z*‖_∞ ≤ Δ - 1. This is main.
-/

namespace OMA.S_g_ip_proximity_delta_minus_1

open Matrix

/-- The feasible region of the linear relaxation (LP): the x ∈ ℝ^n with A x = b and x ≥ 0
(A and b cast from ℤ to ℝ). -/
def lpRegion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x | (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i => (b i : ℝ)) ∧ ∀ j, 0 ≤ x j}

/-- z ∈ ℤ^n is a feasible point of the integer program (IP): A z = b and z ≥ 0. -/
def IsIPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (z : Fin n → ℤ) :
    Prop :=
  A *ᵥ z = b ∧ ∀ j, 0 ≤ z j

/-- z is an optimal solution of (IP), max {c ⬝ᵥ z : A z = b, z ∈ ℤ^n, z ≥ 0}: it is feasible and
no feasible point has a larger objective value. -/
def IsIPOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ)
    (z : Fin n → ℤ) : Prop :=
  IsIPFeasible A b z ∧
    ∀ w : Fin n → ℤ, IsIPFeasible A b w →
      c ⬝ᵥ (fun j => (w j : ℝ)) ≤ c ⬝ᵥ (fun j => (z j : ℝ))

/-- x is an optimal vertex of (LP), max {c ⬝ᵥ x : A x = b, x ≥ 0}: an extreme point of the
feasible region at which the objective attains its maximum over the feasible region. -/
def IsOptimalLPVertex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ Set.extremePoints ℝ (lpRegion A b) ∧ ∀ y ∈ lpRegion A b, c ⬝ᵥ y ≤ c ⬝ᵥ x

/-- Δ(A): the largest absolute value of an m×m minor of A. The m×m column submatrices are
indexed by embeddings f : Fin m ↪ Fin n; the order of the columns only affects the sign. -/
noncomputable def maxAbsMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Finset.univ.sup fun f : Fin m ↪ Fin n => (A.submatrix id f).det.natAbs

/-- gcd(A): the (normalized, so nonnegative) greatest common divisor of the m×m minors of A. -/
noncomputable def gcdMinors {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  Finset.univ.gcd fun f : Fin m ↪ Fin n => (A.submatrix id f).det

/-- For every m ≥ 3, every A ∈ ℤ^{m×n} of full row rank with gcd(A) = 1 and Δ(A) ≥ 2, and every
b ∈ ℤ^m, c ∈ ℝ^n for which (IP) attains a finite optimum, every optimal vertex x* of (LP) has an
optimal integer solution z* with ‖x* - z*‖_∞ ≤ Δ(A) - 1. -/
theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), 3 ≤ m →
      (A.map (Int.cast : ℤ → ℝ)).rank = m →
      gcdMinors A = 1 → 2 ≤ maxAbsMinor A →
      ∀ (b : Fin m → ℤ) (c : Fin n → ℝ),
        (∃ z₀ : Fin n → ℤ, IsIPOptimal A b c z₀) →
        ∀ x : Fin n → ℝ, IsOptimalLPVertex A b c x →
          ∃ z : Fin n → ℤ, IsIPOptimal A b c z ∧
            ∀ j, |x j - (z j : ℝ)| ≤ (maxAbsMinor A : ℝ) - 1 := by
  sorry

end OMA.S_g_ip_proximity_delta_minus_1

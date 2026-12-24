import Mathlib

/-!
# The splitting conjecture for Dirichlet `L`-functions at `1/2` over `𝔽_q[T]` (Yiasemides, Conjecture 1.4)

Source: Michael Yiasemides, *The Hybrid Euler-Hadamard Product Formula for Dirichlet `L`-functions
in `𝔽_q[T]`*, https://arxiv.org/abs/2107.02037 (v1 of 5 July 2021, the only arXiv version),
published in J. Théor. Nombres Bordeaux 36 (2024), 557–619. `main` is Conjecture 1.4 (Splitting
Conjecture), the conjecture named in the abstract: the `2k`-th moment of `L(1/2, χ)` over the
primitive characters of modulus `R` is asymptotic to the `2k`-th moment of the Euler product
`P_X(1/2, χ)` times the `2k`-th moment of the Hadamard product `Z_X(1/2, χ)`. The published text
displays Conjecture 1.4 with the same number, hypotheses and range `X ≤ log_q deg R`.

**Setting** (arXiv v1, Section 2).
* `q` is a prime power, `𝒜 = 𝔽_q[T]`, `𝓜` is the set of monic polynomials and `𝒫` the set of
  monic primes. `|A| = q^{deg A}`. `q` and `k` are fixed in the limits (the proofs write
  `X, deg R →^{q,k} ∞`).
* Definition 2.1. A Dirichlet character of modulus `R ∈ 𝓜` is a `χ : 𝒜 → ℂ` with
  `χ(AB) = χ(A) χ(B)`, `χ(A) = χ(B)` when `A ≡ B (mod R)`, and `χ(A) = 0 ⇔ (A, R) ≠ 1`.
* `S ∣ R` is an *induced modulus* of `χ` if some character `χ₁` of modulus `S` has
  `χ(A) = χ₁(A)` for `(A, R) = 1` (and `χ(A) = 0` otherwise). `χ` is *primitive* if no induced
  modulus has degree `< deg R`. `ϕ*(R)` is the number of primitive characters of modulus `R`,
  and `∑*` is the sum over them. The family is *all* primitive characters, even and odd together.
* Definition 2.4. `L(s, χ) = ∑_{A ∈ 𝓜} χ(A) |A|^{-s}` for `Re s > 1`. For non-trivial `χ` the
  paper shows `∑_{deg A < deg R} χ(A) = 0`, which gives `L(s, χ) = ∑_{A ∈ 𝓜, deg A < deg R} χ(A)
  |A|^{-s}`. This is a polynomial in `q^{-s}` and is the continuation used at `s = 1/2`.
* `Λ` is the von Mangoldt function of `𝒜`: `Λ(P^j) = log |P|` for `P ∈ 𝒫` and `j ≥ 1`, and
  `Λ(A) = 0` otherwise (Lemma 3.1 expands `-L'/L(s, χ) = ∑_{A ∈ 𝓜} χ(A) Λ(A) |A|^{-s}`).

**Theorem 1.2 (hybrid Euler-Hadamard product).** Let `X ≥ 1` be an integer and `χ` a primitive
character of modulus `R ∈ 𝓜 \ {1}`. Then `L(s, χ) = P_X(s, χ) Z_X(s, χ)` for all `s ∈ ℂ`, where
`P_X(s, χ) = exp(∑_{A ∈ 𝓜, deg A ≤ X} χ(A) Λ(A) / (|A|^s log |A|))` and
`Z_X(s, χ) = exp(-∑_ρ U((s - ρ)(log q) X))`, a sum over the zeros `ρ` of `L(s, χ)`, with `U`
built from a smooth weight `u` (by Remark 1.3 the value of `Z_X` does not depend on `u`).

**Conjecture 1.4 (Splitting Conjecture).** For integers `k ≥ 0`,
`(1/ϕ*(R)) ∑*_{χ mod R} |L(1/2, χ)|^{2k} ∼ ((1/ϕ*(R)) ∑*_{χ mod R} |P_X(1/2, χ)|^{2k}) ·
((1/ϕ*(R)) ∑*_{χ mod R} |Z_X(1/2, χ)|^{2k})` as `X, deg R → ∞` with `X ≤ log_q deg R`.

**Status.** `k = 0` is trivial: all three averages are `1`. For `k = 1` the paper proves it from
Theorem 1.5 (the moments of `P_X`), Theorem 1.7 (the second moment of `Z_X`) and the second moment
of `L` of Andrade and Yiasemides (arXiv:1901.06295), all valid for `X ≤ log_q deg R`. For `k = 2`
Theorems 1.5 and 1.8 and the fourth moment of `L` give it only for `X ≤ log_q log deg R`, which
the paper notes is narrower than the range of the conjecture (the published version keeps this
restriction in Theorem 1.8). Every `k ≥ 3` is open. A brief arXiv search found no later work on
this conjecture.

**Correction.** The previous `main` stated Conjecture 1.1, the explicit asymptotic
`f(k) a(k) ∏_{P ∣ R} (∑_m d_k(P^m)² |P|^{-m})⁻¹ (deg R)^{k²}` for the moment of `L(1/2, χ)`
alone, while the site asks for the Splitting Conjecture of the abstract. These are different
claims: Conjecture 1.1 involves no `X`, `P_X` or `Z_X` and says nothing about the moments of
`Z_X`, and the paper notes that Conjecture 1.4, Theorem 1.5 and Conjecture 1.6 give Conjecture 1.1
only in special cases. `main` now states Conjecture 1.4 with the new definitions `PX`, `ZX`,
`momentPX` and `momentZX`; `absVal`, `localSum`, `aConst`, `fConst`, `primeDivisors` and
`mainTerm`, used only by the old `main` and by the merged reduction `R1` written against it, are
removed.

## Formalization notes

* `K` is a finite field with `q = Fintype.card K`. Any prime power is allowed, as in the paper.
  `K : Type` loses nothing, since every finite field is isomorphic to one in `Type`. `N` depends
  only on `K`, `k` and `ε`, so `q` and `k` are fixed and the limit is uniform over `X` and `R`.
  The bound variable `X : ℕ` is the paper's `X`; it is unrelated to the `X` of the notation `K[X]`.
* `DirichletChar R = MulChar (AdjoinRoot R) ℂ`, the multiplicative characters of
  `K[X]/(R)`. `χ(A)` is `χ (AdjoinRoot.mk R A)`. Composing with `A ↦ A mod R` is a bijection from
  these to the characters of Definition 2.1. A `MulChar` is multiplicative with `χ 1 = 1` and
  vanishes exactly on non-units (so `χ(A) = 0 ↔ ¬ IsCoprime A R`, periodic mod `R`).
* `IsInducedModulus` and `IsPrimitive` copy the paper's definitions, with `S` monic. For `S = 1`,
  `K[X]/(1)` is the zero ring and its only character is `1`. So `1` is an induced modulus exactly
  when `χ` is principal, and the principal character is not primitive once `deg R ≥ 1`.
* `phiStar R = Nat.card {χ // IsPrimitive χ}`. `moment k R`, `momentPX k X R` and
  `momentZX k X R` are `(∑ᶠ over primitive χ of ‖F χ‖^{2k}) / phiStar R` for `F = Lhalf`,
  `PX X` and `ZX X`. For monic `R` the set of characters is finite, so the `finsum` is a genuine
  finite sum.
* `Lhalf χ = ∑_{n < deg R} ∑_{A ∈ 𝓜, deg A = n} χ(A) / (√q)^n`, the paper's polynomial at
  `s = 1/2`, since `|A|^{1/2} = (√q)^{deg A}`. A `tsum` over all monic `A` is avoided because it
  does not converge absolutely at `s = 1/2`.
* `PX X χ = P_X(1/2, χ)`. The `A` with `Λ(A) ≠ 0` are the prime powers `A = P^j` (`P ∈ 𝒫`,
  `j ≥ 1`, written so in exactly one way), and for them `Λ(A) / log |A| = 1/j`,
  `|A|^{1/2} = (√q)^{j deg P}` and `deg A ≤ X ⇔ j ≤ ⌊X / deg P⌋`. So the exponent is
  `∑_{deg P ≤ X} ∑_{j=1}^{⌊X / deg P⌋} χ(P)^j / (j (√q)^{j deg P})`, which is how the paper
  writes `P_X(1/2, χ)` in the proof of Lemma 4.1. The monic primes of degree `n` are
  `(monicOfDegree K n).filter Irreducible`, and `X / n` is the floor in `ℕ`.
* `ZX X χ = Lhalf χ / PX X χ`. `P_X(1/2, χ)` is an exponential, hence non-zero, and Theorem 1.2
  gives `L(1/2, χ) = P_X(1/2, χ) Z_X(1/2, χ)` for every primitive `χ` of modulus `R ≠ 1` and every
  integer `X ≥ 1`. So this is the paper's value of `Z_X(1/2, χ)`, also at a zero of `L`, where the
  paper takes a limit equal to `0`; the paper itself evaluates the moments of `Z_X` as moments of
  `L(1/2, χ) P_X(1/2, χ)⁻¹` (Theorems 1.7 and 1.8). Theorem 1.2 covers even and odd `χ` alike:
  for even `χ`, `L(s, χ)` also vanishes where `q^{-s} = 1`, and the contour shift in the proof of
  Lemma 3.4 passes every zero of `L(s, χ)`. The zeros, `U` and `u` are not needed. In
  `main`, `R ≠ 1` holds because `deg R ≥ q^X ≥ 1`, and `X ≥ 1` may be assumed because `N` is
  chosen by the prover.
* The joint limit `X, deg R → ∞` with `X ≤ log_q deg R` is written `∀ X ≥ N, ∀ R` monic with
  `q^X ≤ deg R`, which is `X ≤ log_q deg R`. In this range `deg R ≥ q^X > X`, so `X → ∞` already
  forces `deg R → ∞`, and the two formulations are equivalent.
* `∼` is written as `|M_L - M_P · M_Z| ≤ ε · (M_P · M_Z)`. When `phiStar R > 0`, `M_P > 0` (since
  `P_X ≠ 0`), and `M_Z = 0` forces `M_L = 0`; so whenever `M_P · M_Z > 0` this is
  `|M_L / (M_P · M_Z) - 1| ≤ ε`.
* The hypothesis `0 < phiStar R` matters only when the averages are `0/0`. By Corollary 2.3, `ϕ*`
  is multiplicative with `ϕ*(P) = |P| - 2` and `ϕ*(P^e) = |P|^{e-2}(|P| - 1)²` for `e ≥ 2`. So
  `ϕ*(R) = 0` iff `q = 2` and `T` or `T + 1` divides `R` exactly once. For these `R` the paper's
  averages are undefined, and `main` says nothing about them. For every `X` there is a monic `R`
  with `q^X ≤ deg R` and `ϕ*(R) > 0` (for example a monic prime of degree `q^X + 1`), so `main` is
  not vacuous.
* `k : ℕ` matches *for integers `k ≥ 0`*; at `k = 0` all three averages equal `1`, so that case
  holds trivially.
-/

namespace OMA.S_arxiv_2107_02037

open Polynomial

open scoped Classical

/-- The monic polynomials of degree `m` over the finite field `K`. -/
noncomputable def monicOfDegree (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  Finset.univ.image fun c : Fin m → K => X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)

/-- A Dirichlet character of modulus `R`: a multiplicative character of `𝔽_q[T]/(R)`, so
`χ(A) = χ (A mod R)` is multiplicative, `R`-periodic, and `0` exactly when `(A, R) ≠ 1`. -/
abbrev DirichletChar {K : Type} [Field K] (R : K[X]) : Type :=
  MulChar (AdjoinRoot R) ℂ

/-- `S` is an induced modulus of `χ` (modulus `R`): `S ∣ R` and some character `χ₁` of modulus
`S` agrees with `χ` on every `A` coprime to `R`. -/
def IsInducedModulus {K : Type} [Field K] {R : K[X]} (χ : DirichletChar R) (S : K[X]) : Prop :=
  S ∣ R ∧ ∃ χ₁ : DirichletChar S, ∀ A : K[X], IsCoprime A R →
    χ (AdjoinRoot.mk R A) = χ₁ (AdjoinRoot.mk S A)

/-- `χ` is primitive: it has no induced modulus `S ∈ 𝓜` with `deg S < deg R`. -/
def IsPrimitive {K : Type} [Field K] {R : K[X]} (χ : DirichletChar R) : Prop :=
  ¬ ∃ S : K[X], S.Monic ∧ S.natDegree < R.natDegree ∧ IsInducedModulus χ S

/-- `ϕ*(R)`, the number of primitive characters of modulus `R`. -/
noncomputable def phiStar {K : Type} [Field K] (R : K[X]) : ℕ :=
  Nat.card {χ : DirichletChar R // IsPrimitive χ}

/-- `L(1/2, χ) = ∑_{A ∈ 𝓜, deg A < deg R} χ(A) |A|^{-1/2}` with `|A|^{1/2} = (√q)^{deg A}`. -/
noncomputable def Lhalf {K : Type} [Field K] [Fintype K] {R : K[X]} (χ : DirichletChar R) : ℂ :=
  ∑ n ∈ Finset.range R.natDegree, ∑ A ∈ monicOfDegree K n,
    χ (AdjoinRoot.mk R A) / (Real.sqrt (Fintype.card K) : ℂ) ^ n

/-- `(1/ϕ*(R)) ∑*_{χ mod R} |L(1/2, χ)|^{2k}`. -/
noncomputable def moment {K : Type} [Field K] [Fintype K] (k : ℕ) (R : K[X]) : ℝ :=
  (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), ‖Lhalf χ‖ ^ (2 * k)) / (phiStar R : ℝ)

/-- The Euler product `P_X(1/2, χ) = exp(∑_{A ∈ 𝓜, deg A ≤ X} χ(A) Λ(A) / (|A|^{1/2} log |A|))`
of Theorem 1.2, written over the prime powers `A = P^j` as in the proof of Lemma 4.1:
`exp(∑_{deg P ≤ X} ∑_{j=1}^{⌊X / deg P⌋} χ(P)^j / (j |P|^{j/2}))`, where `P` runs over the monic
irreducible polynomials and `|P|^{j/2} = (√q)^{j deg P}`. -/
noncomputable def PX {K : Type} [Field K] [Fintype K] {R : K[X]} (X : ℕ)
    (χ : DirichletChar R) : ℂ :=
  Complex.exp (∑ n ∈ Finset.Icc 1 X, ∑ P ∈ (monicOfDegree K n).filter Irreducible,
    ∑ j ∈ Finset.Icc 1 (X / n),
      χ (AdjoinRoot.mk R P) ^ j / ((j : ℂ) * (Real.sqrt (Fintype.card K) : ℂ) ^ (j * n)))

/-- The Hadamard product `Z_X(1/2, χ)` of Theorem 1.2. That theorem gives
`L(1/2, χ) = P_X(1/2, χ) Z_X(1/2, χ)` for primitive `χ` of modulus `R ≠ 1` and integers `X ≥ 1`,
and `P_X(1/2, χ) ≠ 0`, so `Z_X(1/2, χ) = L(1/2, χ) / P_X(1/2, χ)`. -/
noncomputable def ZX {K : Type} [Field K] [Fintype K] {R : K[X]} (X : ℕ)
    (χ : DirichletChar R) : ℂ :=
  Lhalf χ / PX X χ

/-- `(1/ϕ*(R)) ∑*_{χ mod R} |P_X(1/2, χ)|^{2k}`. -/
noncomputable def momentPX {K : Type} [Field K] [Fintype K] (k X : ℕ) (R : K[X]) : ℝ :=
  (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), ‖PX X χ‖ ^ (2 * k)) / (phiStar R : ℝ)

/-- `(1/ϕ*(R)) ∑*_{χ mod R} |Z_X(1/2, χ)|^{2k}`. -/
noncomputable def momentZX {K : Type} [Field K] [Fintype K] (k X : ℕ) (R : K[X]) : ℝ :=
  (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), ‖ZX X χ‖ ^ (2 * k)) / (phiStar R : ℝ)

/-- Conjecture 1.4 (Splitting Conjecture) of Yiasemides (arXiv:2107.02037). Fix `𝔽_q` and an
integer `k ≥ 0`. As `X, deg R → ∞` with `X ≤ log_q deg R`, over monic `R ∈ 𝔽_q[T]` that have
primitive characters, `(1/ϕ*(R)) ∑*_{χ mod R} |L(1/2, χ)|^{2k} ∼
((1/ϕ*(R)) ∑*_{χ mod R} |P_X(1/2, χ)|^{2k}) · ((1/ϕ*(R)) ∑*_{χ mod R} |Z_X(1/2, χ)|^{2k})`. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ R : K[X], R.Monic → Fintype.card K ^ X ≤ R.natDegree →
        0 < phiStar R →
          |moment k R - momentPX k X R * momentZX k X R| ≤
            ε * (momentPX k X R * momentZX k X R) := by
  sorry

end OMA.S_arxiv_2107_02037

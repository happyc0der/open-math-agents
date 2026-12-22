import Mathlib

/-!
# The Diophantine problem in finitely generated commutative rings

Source: https://arxiv.org/abs/2012.09787
Credit: @happyc0der

A. Garreta, A. Miasnikov and D. Ovchinnikov, The Diophantine problem in finitely generated
commutative rings, arXiv:2012.09787 (v1 of 17 Dec 2020, v2 of 14 Jan 2021). Version v3 of
5 Feb 2021 withdraws the preprint because an almost identical result to its main theorem is in
K. Eisentraeger's PhD thesis; this does not affect the conjecture or the definitions below.
The abstract (v1 and v2) says:

  In the remaining case where R has finite rank and zero characteristic, we see that O is a ring
  of algebraic integers, and then the long-standing conjecture that Z is always interpretable by
  systems of equations in a ring of algebraic integers carries over to R.

The notions, as the paper defines them (Sections 2 and 3 of v2):
* Definition 2.1. In a ring R, a subset A of R^n for some n ≥ 1 is called definable by equations
  (or e-definable) in R if there exists a system of polynomial equations in R, say
  Σ_A(x_1, ..., x_n, y_1, ..., y_m), such that for any tuple (a_1, ..., a_n) in R^n, one has that
  (a_1, ..., a_n) is in A if and only if the system Σ_A(a_1, ..., a_n, y_1, ..., y_m) on the
  variables (y_1, ..., y_m) has a solution in R.
* Definition 2.2. Let R_1 and R_2 be two rings. One says that R_1 is interpretable by equations
  (or e-interpretable) in R_2 if there exist n ≥ 1, a subset A of R_2^n and a surjective map
  φ : A → R_1 such that: A is e-definable in R_2; the preimage by φ of the graph of the addition
  operation of R_1, i.e. {(x, y, z) ∈ A^3 | φ(x) + φ(y) = φ(z)}, is e-definable in R_2; similarly,
  the preimage of the graph of multiplication in R_1, as well as the preimage
  {(x, y) ∈ A^2 | φ(x) = φ(y)} of the identity relation of R_1, are e-definable in R_2.
* A polynomial equation in R is p(x_1, ..., x_k) = 0 with p a polynomial with coefficients in R
  (Section 2), and the systems are finite (Introduction). Throughout the paper rings are
  associative, commutative and unitary.
* The ring of integers O_K of a number field K (a finite field extension of Q) is the integral
  closure of Z in K, and is called a ring of algebraic integers (Section 3; the Introduction also
  says: rings of algebraic integers O, integral closures of Z in finite field extensions of Q).

What main states: the conjecture, in the direction the authors expect: for every number field K,
the ring Z is e-interpretable in O_K. A disproof of main would give a number field K such that Z
is not e-interpretable in O_K.

Modelling choices:
* A number field is a field K with [NumberField K] (characteristic zero and finite dimensional
  over Q; K may live in any universe). Its ring of algebraic integers is Mathlib's 𝓞 K
  (NumberField.RingOfIntegers K), defined as the integral closure of Z in K. Every finite field
  extension of Q is, up to isomorphism, such a K.
* IsEDefinable S is Definition 2.1 for a set S of points ι → R, with the coordinates indexed by a
  type ι instead of 1, ..., n (it is used only for the finite types Fin n, Fin 3 × Fin n and
  Fin 2 × Fin n with n ≥ 1). The auxiliary variables y are indexed by Fin m (any m, also m = 0);
  the system is a finite family P : Fin k → MvPolynomial (ι ⊕ Fin m) R of polynomials with
  coefficients in R (any k, also k = 0), each read as the equation P i = 0; the system has a
  solution at a when some b : Fin m → R makes every P i vanish at the point Sum.elim a b.
* IsEInterpretable R₁ R₂ is Definition 2.2 for commutative rings, used with R₁ = ℤ and R₂ = 𝓞 K.
  A point of R₂^n is a function Fin n → R₂, and φ is a function on the subtype A, required to be
  surjective. A triple (x, y, z) of points of R₂^n, that is a point of R₂^(3n), is a function
  p : Fin 3 × Fin n → R₂ with blocks x = Function.curry p 0, y = Function.curry p 1 and
  z = Function.curry p 2 (pairs likewise with Fin 2 × Fin n). Indexing the 3n coordinates by
  Fin 3 × Fin n instead of 1, ..., 3n only renames variables, which does not change which sets are
  e-definable. The condition (x, y, z) ∈ A^3 is the existential over h, whose components are the
  membership proofs used to apply φ.
* As in Definition 2.2, only addition, multiplication and equality of R₁ are interpreted (no
  constants), the equations may use any coefficients from R₂, and nothing is required of φ
  beyond these conditions (no computability).

Not stated: the stronger conjecture of Denef and Lipshitz that Z is Diophantine in O_K (cited in
the Introduction), and the consequences for the Diophantine problem in finitely generated rings
(Theorem 4.17 of the paper).

Status (for the reviewer): Koymans and Pagano (arXiv:2412.01768, Theorem 1.2) prove that Z is
Diophantine over O_K for every number field K, and Alpöge, Bhargava, Ho and Shnidman
(arXiv:2501.18774) recover this. A Diophantine definition of Z in O_K makes the identity map of
Z an e-interpretation (Remark 2.10 of the paper), so main is expected to be true.
-/

namespace OMA.S_arxiv_2012_09787

open scoped NumberField

/-- Definition 2.1 (e-definable set). A set `S` of points `a : ι → R` is e-definable in the
commutative ring `R` if there are `m` auxiliary variables and a finite system of polynomial
equations `P i = 0` (`i : Fin k`) with coefficients in `R`, in the variables `x_j` (`j : ι`) and
`y_1, ..., y_m`, such that `a ∈ S` exactly when the system has a solution `y = b ∈ R^m` at `x = a`.
-/
def IsEDefinable {R : Type*} [CommRing R] {ι : Type*} (S : Set (ι → R)) : Prop :=
  ∃ (m k : ℕ) (P : Fin k → MvPolynomial (ι ⊕ Fin m) R),
    ∀ a : ι → R, a ∈ S ↔ ∃ b : Fin m → R, ∀ i, MvPolynomial.eval (Sum.elim a b) (P i) = 0

/-- Definition 2.2 (interpretability by equations). `R₁` is e-interpretable in `R₂` if for some
`n ≥ 1` there are a set `A` of points of `R₂^n` and a surjective map `φ : A → R₁` such that `A`,
the preimage `{(x, y, z) ∈ A^3 | φ x + φ y = φ z}` of the graph of addition, the preimage
`{(x, y, z) ∈ A^3 | φ x * φ y = φ z}` of the graph of multiplication and the preimage
`{(x, y) ∈ A^2 | φ x = φ y}` of equality are all e-definable in `R₂`. A point `(x, y, z)` of
`R₂^(3n)` is written `p : Fin 3 × Fin n → R₂`, with blocks `x = Function.curry p 0`,
`y = Function.curry p 1`, `z = Function.curry p 2`. -/
def IsEInterpretable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (A : Set (Fin n → R₂)) (φ : A → R₁),
    Function.Surjective φ ∧
    IsEDefinable A ∧
    IsEDefinable {p : Fin 3 × Fin n → R₂ | ∃ h : ∀ i, Function.curry p i ∈ A,
      φ ⟨Function.curry p 0, h 0⟩ + φ ⟨Function.curry p 1, h 1⟩ = φ ⟨Function.curry p 2, h 2⟩} ∧
    IsEDefinable {p : Fin 3 × Fin n → R₂ | ∃ h : ∀ i, Function.curry p i ∈ A,
      φ ⟨Function.curry p 0, h 0⟩ * φ ⟨Function.curry p 1, h 1⟩ = φ ⟨Function.curry p 2, h 2⟩} ∧
    IsEDefinable {p : Fin 2 × Fin n → R₂ | ∃ h : ∀ i, Function.curry p i ∈ A,
      φ ⟨Function.curry p 0, h 0⟩ = φ ⟨Function.curry p 1, h 1⟩}

/-- The conjecture quoted in the abstract of arXiv:2012.09787: for every number field `K`, the
ring `ℤ` is interpretable by systems of equations in the ring of algebraic integers `𝓞 K`. -/
theorem main : ∀ (K : Type*) [Field K] [NumberField K], IsEInterpretable ℤ (𝓞 K) := by
  sorry

end OMA.S_arxiv_2012_09787

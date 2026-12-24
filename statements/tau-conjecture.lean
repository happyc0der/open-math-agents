import Mathlib

/-!
# Shub–Smale τ-conjecture (Smale's fourth problem)

Source: https://zenodo.org/records/22035884 (F. Santibañez-Leal, The bottom of the Shub–Smale
tau conjecture: an exact census of integer roots for constant-free straight-line programs of
length at most eight, preprint v0.03, Conjecture 1.1). Further references on the site: TCS500
problem TCS-6666; M. Shub and S. Smale, Duke Math. J. 81 (1995) 47–54; S. Smale, Mathematical
problems for the next century (1998), Problem 4.

Site statement: Is there a constant C such that every nonzero integer polynomial f in one
variable has at most (1+τ(f))^C distinct integer roots, where τ(f) is the size of the smallest
straight-line program from 1 and x using +,−,×?

Conjecture 1.1 of the preprint: there is a universal constant κ ≥ 1 such that every nonzero
f ∈ ℤ[x] satisfies z(f) ≤ (1 + τ(f))^κ, where z(f) is the number of distinct roots of f in ℤ.
The conjecture is open (the site lists no solution; Shub and Smale showed that it implies
P ≠ NP over ℂ in the Blum–Shub–Smale model, and Bürgisser that it implies VP⁰ ≠ VNP⁰).
`main` asserts the conjecture, i.e. the positive answer; a proof of `¬ main` answers the
question in the negative.

## Modelling choices

* A straight-line program with `k` operations is recorded by its register values
  `v 0, …, v (k + 1)` in `ℤ[X]` (`IsSLP`): `v 0 = 1`, `v 1 = X`, and for each `i < k` the register
  `v (i + 2)` equals `v a + v b`, `v a - v b` or `v a * v b` for some earlier registers
  `a, b < i + 2`. Operands may coincide and registers may be reused any number of times. No other
  constant is free: `0`, `-1`, `2`, … cost operations, as in the site text (from 1 and x) and in
  TCS500. (The preprint also lets `-1` and `0` be free inputs. Its τ is at most ours and at
  least ours minus 2, and such a bounded shift gives an equivalent conjecture, because the
  nonzero polynomials of cost 0 have at most one integer root.)
* `f` is computed when it is the value of some register, the designated output (`HasSLP`), so
  `τ 1 = τ X = 0`, matching the bound `1 + τ(f)` (TCS500: with no operation only 1 or x can be
  output). Requiring the output to be the last register would change only `τ 1`, to `1`.
* `τ f = sInf {k | HasSLP k f}` counts operations (the size of the program; counting the two
  input registers as well would shift τ by 2, which by the remark above gives an equivalent
  conjecture). The set is nonempty for every `f`, since every integer polynomial is built from
  `1` and `X` by `+`, `-`, `×`, so this is the true minimum and not a junk value.
* The number of distinct integer roots is `f.roots.toFinset.card`: for `f ≠ 0`, `Polynomial.roots`
  is the multiset of roots of `f` in `ℤ`, so this counts each integer `a` with `f(a) = 0` once,
  regardless of multiplicity. The zero polynomial is excluded, as in the source.
* The exponent is a natural number `C`. This is equivalent to a real exponent (as `1 + τ f ≥ 1`,
  `(1 + τ f)^c ≤ (1 + τ f)^⌈c⌉`) and to requiring `C ≥ 1` (a valid exponent stays valid when it is
  increased, and `C = 0` already fails for `X^3 - X`, which has three integer roots).
-/

namespace OMA.S_tau_conjecture

open scoped Polynomial

/-- `v` lists the register values of a straight-line program with `k` operations over `ℤ[X]`:
`v 0 = 1`, `v 1 = X`, and for each `i < k` the register `v (i + 2)` is the sum, difference or
product of two earlier registers `v a`, `v b` with `a, b < i + 2` (`a = b` allowed). -/
def IsSLP (k : ℕ) (v : Fin (k + 2) → ℤ[X]) : Prop :=
  v 0 = 1 ∧ v 1 = Polynomial.X ∧
    ∀ i : Fin k, ∃ a b : Fin (k + 2), a < i.addNat 2 ∧ b < i.addNat 2 ∧
      (v (i.addNat 2) = v a + v b ∨ v (i.addNat 2) = v a - v b ∨
        v (i.addNat 2) = v a * v b)

/-- `f` is computed by a straight-line program with `k` operations from `1` and `X`: it is the
value of one of the registers (the designated output). -/
def HasSLP (k : ℕ) (f : ℤ[X]) : Prop :=
  ∃ v : Fin (k + 2) → ℤ[X], IsSLP k v ∧ ∃ j, v j = f

/-- `τ(f)`: the least number of `+`, `-`, `×` operations in a straight-line program from `1` and
`X` that computes `f`. The defining set is nonempty for every `f`. -/
noncomputable def tau (f : ℤ[X]) : ℕ := sInf {k | HasSLP k f}

/-- The Shub–Smale τ-conjecture: there is a constant `C` such that every nonzero `f ∈ ℤ[X]` has
at most `(1 + τ(f))^C` distinct integer roots. -/
theorem main :
    ∃ C : ℕ, ∀ f : ℤ[X], f ≠ 0 → f.roots.toFinset.card ≤ (1 + tau f) ^ C := by
  sorry

end OMA.S_tau_conjecture

import Mathlib

/-!
# Does a Kloosterman sum composed with a rational function exhibit square root cancellation?

Source: https://mathoverflow.net/questions/290311 (Mark Lewko, CC BY-SA).
Credit: @happyc0der

The source: “Denote the classical Kloosterman and Salié sums, respectively, as
`KL(a,b) = ∑_{r ∈ F_*} e(ar + b/r)` and `SL(a,b) = ∑_{r ∈ F_*} χ(r) e(ar + b/r)`, where `χ(·)` is
the quadratic character. It follows from Weil's proof of the Riemann hypothesis for curves (or
more elementary considerations in the case of `SL(a,b)`) that for `a,b ≠ 0` that
`|K(a,b)|, |SL(a,b)| ≲ |F|^{1/2}`. [...] Let `R(t)` be a rational function in `t`. For `b ≠ 0`
can one prove `|∑'_{t ∈ F} KL(R(t),b)| ≲ |F|` and/or `|∑'_{t ∈ F} SL(R(t),b)| ≲ |F|`, where `∑'`
denotes the exclusion of the poles of `R(t)`. Of course the implicit constant should depend on
`R` but be independent of the field? I'm particularly interested in the special case when the
numerator and denominator of `R` have degree 2, but would be very interested in the general
case as well.”

`main` asserts the positive answer for the Kloosterman sum (the question of the title): for
every degree bound `d` there is a constant `C` such that for every finite field `F`, every
nontrivial additive character `ψ` of `F`, every non-constant rational function `R ∈ F(t)` whose
numerator and denominator have degree at most `d`, and every `b ≠ 0`,
`‖∑_{t ∈ F, t not a pole of R} KL(R(t), b)‖ ≤ C · |F|`.
A disproof of `main` would answer no for the Kloosterman sum, in this uniform sense.

Reading choices, where the source leaves something implicit:
* `F` is any finite field (the source writes `F`, `F_*` and `|F|`), of any characteristic: the
  Kloosterman sum needs no restriction on the characteristic (only the Salié sum, through `χ`,
  needs odd characteristic).
* `e(·)` is a nontrivial additive character `ψ : F → ℂ` (`AddChar F ℂ` with `ψ ≠ 1`). For
  `F = 𝔽_p` the source's `e(x) = exp(2πix/p)` is one of them; for general `F` the standard
  choice is `e(Tr(x)/p)`. Quantifying over every `ψ ≠ 1` is equivalent to using the standard
  one: every nontrivial character is `x ↦ e(Tr(cx)/p)` for some `c ≠ 0`, which turns `KL(a, b)`
  into `KL(ca, cb)`, that is, `R` into `cR` (same numerator and denominator degrees) and `b` into
  `cb ≠ 0`.
* `F_*` is the unit group `Fˣ`, so `kl ψ a b = ∑_{r ∈ Fˣ} ψ(a r + b / r)`.
* `R` is an element of Mathlib's `RatFunc F`, in lowest terms `R.num / R.denom` (coprime, with
  `R.denom` monic). The poles of `R` in `F` are the roots of `R.denom`; `∑'` runs over the other
  `t ∈ F`, where `R(t) = R.num(t) / R.denom(t)`. Zeros of `R` are kept (there `KL(0, b) = -1`).
* The implicit constant: as the field varies, `R` has to be a rational function over each field,
  so the constant may depend only on a bound `d` for the degrees of the numerator and the
  denominator of `R` (as in the Weil bound; the Deligne argument sketched in the answer also
  gives a constant that depends only on the degree). This uniform version implies the other
  readings of the dependence on `R`: a fixed `R ∈ ℚ(t)` reduced modulo primes `p` (the finitely
  many `p` where the reduction is undefined, constant, or has other poles are absorbed into the
  constant), and a fixed `R ∈ 𝔽_p(t)` with `F` running over the finite extensions of `𝔽_p`.
  Since `b` and `ψ` live in the varying field, `C` does not depend on them either.
* `R` is non-constant (`R ≠ C c` for every `c ∈ F`). The question does not say so, but the answer
  does (it is fine as long as `R` is non-constant), and it is needed: for `R = c` the sum is
  `|F| · KL(c, b)`, and since `∑_{a ∈ F} |KL(a, b)|^2 = |F| (|F| - 1)`, some `c` has
  `|KL(c, b)|^2 ≥ |F| - 1`, so for that `c` the sum has size at least `|F| (|F| - 1)^{1/2}`.
* `≲ |F|` is read as `≤ C · |F|` for every finite field; finitely many small fields can always
  be absorbed into `C`, so this is the same as asking it for large fields.

Not stated here:
* The Salié half of the and/or. With `χ` the quadratic character (odd characteristic) and
  `SL(a, b) = ∑_{r ∈ Fˣ} χ(r) ψ(a r + b / r)`, the analogous bound fails over the fields
  `𝔽_{p^k}` with `p` fixed and `k → ∞`, even for one fixed `R` with integer coefficients: for
  `R = (X^p - X)^2` (degree `2p`), `b = 1/4` and `ψ(x) = e(Tr(x)/p)`, Salié's evaluation gives
  `∑_{t ∈ F} SL(R(t), b) = G · (2q - p)` with `q = |F|` and `G` the quadratic Gauss sum,
  `|G| = √q` (because `Tr(t^p - t) = 0`), which is not `O(q)`. A brute-force computation confirms
  `|∑_t SL(R(t), b)| = √q (2q - p)` for `p = 3, q ≤ 243`, `p = 5, q ≤ 125` and `p = 7, q ≤ 49`.
  Over prime fields `𝔽_p` the Salié bound does hold (Salié's evaluation turns the sum into an
  additive character sum on the curve `y^2 = 4bR(t)`, to which Weil's bound applies when `p` is
  large compared with the degree of `R`; small `p` are covered by the trivial bound). Since the
  question asks for either bound and its title is about Kloosterman sums, `main` states the
  Kloosterman bound only.
* The variant twisted by a multiplicative character in `t`, which the author mentions as a
  further interest. The special case of degree 2 is the case `d = 2` of `main`.

Status (not part of the statement): the one answer (score 2, not accepted) says that the bound
holds for Kloosterman sums whenever `R` is non-constant: `t ↦ KL(R(t), b)` is the trace function
of the pullback by `R` of Deligne's rank 2 Kloosterman sheaf, whose geometric monodromy group
`SL_2` (Katz) is unchanged by the pullback, so the Grothendieck–Lefschetz trace formula and
Deligne's Riemann hypothesis give the bound; it refers to Section 6 of the Polymath8 paper
(arXiv 1402.0811) and to Fouvry–Kowalski–Michel, A study in sums of products. The author asked
for details in a comment. The answer does not discuss the Salié sum.
-/

namespace OMA.S_mo_290311

open Finset

/-- The Kloosterman sum `KL(a, b) = ∑_{r ∈ Fˣ} ψ(a r + b / r)` for the additive character `ψ`
(the source's `e`). `DecidableEq F` provides the finite type structure on `Fˣ`. -/
noncomputable def kl {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ)
    (a b : F) : ℂ :=
  ∑ r : Fˣ, ψ (a * r + b / r)

/-- Square root cancellation for a Kloosterman sum composed with a rational function: for each
degree bound `d` there is `C` with `‖∑'_{t ∈ F} KL(R(t), b)‖ ≤ C · |F|` for every finite field
`F`, every nontrivial additive character `ψ`, every non-constant `R ∈ F(t)` whose numerator and
denominator have degree at most `d`, and every `b ≠ 0`; the sum omits the poles of `R`. -/
theorem main :
    ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ),
      ψ ≠ 1 →
      ∀ R : RatFunc F, R.num.natDegree ≤ d → R.denom.natDegree ≤ d →
        (∀ c : F, R ≠ RatFunc.C c) →
        ∀ b : F, b ≠ 0 →
          ‖∑ t ∈ univ.filter (fun t : F => R.denom.eval t ≠ 0),
              kl ψ (R.num.eval t / R.denom.eval t) b‖ ≤ C * (Fintype.card F : ℝ) := by
  sorry

end OMA.S_mo_290311

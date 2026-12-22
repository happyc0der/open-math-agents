import Mathlib

/-!
# Possible homogeneity of infinite dimensional Sierpinski carpet analogues?

Source: https://mathoverflow.net/questions/89469
Credit: @happyc0der

## Source claim (David Feldman, MathOverflow 89469)

Start with the Hilbert cube `H = I^ω`, thinking of its coordinates as written in ternary
expansion. Construct subsets `S_n` by removing points from `H` if for any `m`, at least `n` of
the coordinates must have a ternary digit equal `1` in the `m`-th place. So `S_0` equals the
empty set, `S_1` equals a countable product of standard Cantor sets; `S_2` projected onto any
two coordinates gives a traditional Sierpinski carpet, etc. The autohomeomorphism group of the
Sierpinski carpet has two orbits and that of the Hilbert cube has one orbit.
Title question: is `S_n` homogeneous? Body question: how many orbits for `S_n`, `n > 1`, under
the natural actions of their autohomeomorphism groups?

## Modelling choices

* The Hilbert cube is `ℕ → unitInterval` with the product topology; coordinates are indexed
  by `ℕ` (starting at `0`), and `S n` carries the subspace topology.
* Ternary expansions: `Real.ofDigits d` for `d : ℕ → Fin 3` is the real number `0.d₀d₁d₂…` in
  base `3`, so the `m`-th place after the ternary point (`m ≥ 1`) is the index `k = m - 1`.
  Expansions ending in `222…` are allowed (for example `1 = 0.222…`), so every number in
  `[0, 1]` has at least one expansion (one or two in fact) and `ForcedOne` is never vacuous
  on the cube.
* Must have a ternary digit equal `1` in the `m`-th place is read as: EVERY ternary expansion
  has digit `1` there (`ForcedOne`). Equivalently `3^m s` lies in the open interval
  `(3j+1, 3j+2)` for some natural `j`, i.e. `s` is inside an open middle third removed at
  level `m` of the Cantor construction. The reading some expansion is excluded by the asker's
  check on `S_1`: `1/3 = 0.1000… = 0.0222…` lies in the Cantor set.
* For any `m` is read as for SOME `m`: a point is removed as soon as there is one place `m` at
  which at least `n` coordinates are forced to have digit `1`; so `S n` is the set of points
  such that at EVERY place fewer than `n` coordinates are forced. The reading for all `m` is
  excluded by the same check: `(4/9, 0, 0, …)` would lie in that version of `S_1` (`4/9` is
  forced to have digit `1` only in place `1`), but `4/9` is not in the Cantor set.
  With these two readings `S_0` is empty, `S_1` is the product of Cantor sets, and the
  projection of `S_2` onto two coordinates is the unit square minus all open middle squares,
  the Sierpinski carpet, matching the asker's three checks.
* At least `n` of the coordinates is counted with `Set.encard`, a value in `ℕ∞`, so infinitely
  many forced coordinates count as at least `n`.
* One orbit of the natural action of the homeomorphism group means: for all `x y` in `S n`
  there is a homeomorphism `h : S n ≃ₜ S n` with `h x = y` (homogeneity).

## What `main` asserts

`main` asserts the positive answer to the title question: `S n` is homogeneous for every
`n ≥ 2`. A disproof of `main` answers no: some `S n` with `n ≥ 2` has at least two orbits.
`main` only distinguishes one orbit from more than one; it does not determine the exact number
of orbits asked for in the body, for which the source proposes no value.

## Remark (informal, not checked in Lean)

The formalizer expects `main` to be false. Sketch for `n ≥ 2`: let `p` have `n - 1`
coordinates equal to `1/2 = 0.111…` (forced at every place) and all other coordinates `0`.
Near `p` these `n - 1` coordinates stay in the open middle third `(1/3, 2/3)`, so every
coordinate left free by a basic neighbourhood must avoid `(1/3, 2/3)` while it can still take
the values `0` and `1`; hence `S n` is not connected im kleinen at `p`. At the point `0` the
sets of `x ∈ S n` with `x i ≤ 3^(-r)` for `i < N` are connected neighbourhoods (truncate to
finitely many coordinates and use the self-similar Menger-type structure), so `S n` is
connected im kleinen at `0`, and no homeomorphism maps `0` to `p`.
-/

namespace OMA.S_mo_89469

/-- `ForcedOne k s`: every ternary expansion `0.d₀d₁d₂…` of `s` has digit `dₖ = 1`, that is,
`s` must have ternary digit `1` in place `k + 1` after the ternary point. -/
def ForcedOne (k : ℕ) (s : ℝ) : Prop :=
  ∀ d : ℕ → Fin 3, Real.ofDigits d = s → d k = 1

/-- `S n`: the points `x` of the Hilbert cube such that, for every place, fewer than `n`
coordinates `x i` must have ternary digit `1` in that place. -/
def S (n : ℕ) : Set (ℕ → unitInterval) :=
  {x | ∀ k : ℕ, {i : ℕ | ForcedOne k (x i : ℝ)}.encard < n}

/-- Title question, positive direction: for every `n ≥ 2` the homeomorphism group of `S n`
acts on `S n` with a single orbit. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ x y : S n, ∃ h : S n ≃ₜ S n, h x = y := by
  sorry

end OMA.S_mo_89469

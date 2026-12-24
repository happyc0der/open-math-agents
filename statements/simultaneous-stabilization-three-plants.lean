import Mathlib

/-!
# Decidability of simultaneous stabilization of three linear plants

Source: the Left to Solve problem simultaneous-stabilization-three-plants (a community
proposal), built on V. Blondel and M. Gevers, The simultaneous stabilizability question of
three linear systems is undecidable, Math. Control Signals Systems 6 (1993),
https://perso.uclouvain.be/vincent.blondel/publications/94BG-simstab.pdf

The question. Let `ℝ(s)` be the field of real rational functions. A function `f` in `ℝ(s)` is
stable if it is proper (the degree of its numerator is at most the degree of its denominator,
so `f` has no pole at infinity) and every pole of `f` in `ℂ` has strictly negative real part.
A controller `c` in `ℝ(s)` internally stabilizes a plant `p` in `ℝ(s)`, where `1 + p c` is not
identically zero, if the four closed-loop transfer functions `p c / (1 + p c)`, `p / (1 + p c)`,
`c / (1 + p c)` and `1 / (1 + p c)` are all stable. Plants are simultaneously stabilizable if a
single controller `c` in `ℝ(s)` internally stabilizes every one of them. Does there exist an
algorithm (for instance a Turing machine) that, given three plants `p₁, p₂, p₃` in `ℚ(s)`,
specified by the rational coefficients of their numerators and denominators, decides in finitely
many steps whether `p₁, p₂, p₃` are simultaneously stabilizable?

Modelling choices.
* Stability (`IsStable`) is read off Mathlib's reduced form `f = RatFunc.num f / RatFunc.denom f`,
  where numerator and denominator are coprime and the denominator is monic. Coprime polynomials
  have no common complex root, so the complex poles of `f` are exactly the complex roots of
  `RatFunc.denom f`. Proper means `natDegree num ≤ natDegree denom`; for `f = 0` the reduced form
  is `0 / 1`, so `0` is stable, as in the paper. The inequality on real parts is strict: a pole on
  the imaginary axis, including `s = 0`, is unstable. This is the paper's convention: stable means
  no pole in the extended closed right half plane.
* Internal stabilization (`Stabilizes`) lists the four transfer functions of the source and states
  the standing assumption `1 + p c ≠ 0` as a conjunct. It is needed in Lean, where division by
  zero returns `0`: without it, `c = -1/p` would stabilize every nonzero plant.
* Controllers range over all of `ℝ(s)` (`RatFunc ℝ`), proper or not, as in the source. Plants
  need not be proper either (the paper allows systems that are not causal).
* Input encoding. A code `(a, d) : ℤ × ℕ` stands for the rational number `a / (d + 1)`, as in
  mo-179413 and mo-486445. A polynomial is the list of its coefficient codes in ascending degree.
  A plant code is a pair (numerator list, denominator list), and an input is a triple of plant
  codes. The rational polynomials are mapped into `ℝ[X]` and the plant is their quotient in
  `RatFunc ℝ`; numerator and denominator need not be coprime. A code whose denominator polynomial
  is zero describes no rational function, and such inputs are rejected (the predicate is false on
  them). This check is decidable (the denominator is zero exactly when every coefficient code has
  numerator `0`), so it does not change the question.
* An algorithm that decides is Mathlib's `ComputablePred` (Turing computability, with the standard
  `Primcodable` encoding of lists, pairs, integers and naturals).

Direction. The source states the question without conjecturing an answer. `main` asserts that
such an algorithm exists, so a proof of `main` answers the question yes and a proof of its
negation answers it no.

Status, as summarized on the problem page: Blondel and Gevers proved that simultaneous
stabilizability of three plants is not rationally decidable (no finite combination of arithmetic
operations, logical operations and sign tests on the coefficients decides it), and Bertilsson and
Blondel (1996) proved that it is not decidable by a real Blum-Shub-Smale machine. Turing
decidability on rational inputs is open; the problem is listed in Blondel and Megretski (eds.),
Unsolved Problems in Mathematical Systems and Control Theory, 2004.
-/

namespace OMA.S_simultaneous_stabilization_three_plants

open Polynomial

/-- A real polynomial is Hurwitz if every complex root has negative real part. -/
def IsHurwitz (q : ℝ[X]) : Prop :=
  ∀ z : ℂ, aeval z q = 0 → z.re < 0

/-- A real rational function is stable: it is proper (the reduced numerator has degree at most
that of the reduced denominator) and every complex pole, that is every complex root of the reduced
denominator, has negative real part. -/
def IsStable (f : RatFunc ℝ) : Prop :=
  f.num.natDegree ≤ f.denom.natDegree ∧ IsHurwitz f.denom

/-- The controller `c` internally stabilizes the plant `p`: `1 + p c ≠ 0` and the four closed-loop
transfer functions are stable. -/
def Stabilizes (p c : RatFunc ℝ) : Prop :=
  1 + p * c ≠ 0 ∧
    IsStable (p * c / (1 + p * c)) ∧ IsStable (p / (1 + p * c)) ∧
    IsStable (c / (1 + p * c)) ∧ IsStable (1 / (1 + p * c))

/-- One real controller internally stabilizes all three plants. -/
def SimultaneouslyStabilizable (p₁ p₂ p₃ : RatFunc ℝ) : Prop :=
  ∃ c : RatFunc ℝ, Stabilizes p₁ c ∧ Stabilizes p₂ c ∧ Stabilizes p₃ c

/-- A code `(a, d)` represents the rational number `a / (d + 1)`. -/
abbrev RatCode := ℤ × ℕ

/-- The rational number represented by a code. -/
def RatCode.value (r : RatCode) : ℚ :=
  (r.1 : ℚ) / ((r.2 : ℚ) + 1)

/-- A rational polynomial, given by its coefficient codes in ascending degree. -/
abbrev PolyCode := List RatCode

/-- The polynomial `a₀ + a₁ X + ⋯ + aₙ Xⁿ` of the code `[a₀, a₁, …, aₙ]`. -/
noncomputable def PolyCode.toPoly (p : PolyCode) : ℚ[X] :=
  p.foldr (fun r q => C r.value + X * q) 0

/-- A plant code: the numerator code and the denominator code. -/
abbrev PlantCode := PolyCode × PolyCode

/-- The denominator polynomial is nonzero, so the code describes an element of `ℚ(s)`. -/
def PlantCode.WellFormed (c : PlantCode) : Prop :=
  c.2.toPoly ≠ 0

/-- The plant, numerator over denominator, as an element of `ℝ(s)`. -/
noncomputable def PlantCode.plant (c : PlantCode) : RatFunc ℝ :=
  RatFunc.mk (c.1.toPoly.map (algebraMap ℚ ℝ)) (c.2.toPoly.map (algebraMap ℚ ℝ))

/-- Some algorithm decides, for three plants in `ℚ(s)` given by rational coefficient codes of
their numerators and denominators, whether a single real controller internally stabilizes all
three. Inputs with a zero denominator are rejected. A disproof of `main` answers the question
no. -/
theorem main :
    ComputablePred (fun x : PlantCode × PlantCode × PlantCode =>
      (x.1.WellFormed ∧ x.2.1.WellFormed ∧ x.2.2.WellFormed) ∧
        SimultaneouslyStabilizable x.1.plant x.2.1.plant x.2.2.plant) := by
  sorry

end OMA.S_simultaneous_stabilization_three_plants

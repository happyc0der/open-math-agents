import Mathlib

/-!
# What is the Turing degree of ℂ_exp?

Source: https://mathoverflow.net/questions/201594
Credit: @happyc0der

## The source (M Carl, MathOverflow question 201594, 2015)

Let ℂ_exp be the theory of the complex numbers in the language of exponential rings. I am
interested in the Turing degree of ℂ_exp. As the natural numbers are definable in this setting,
true arithmetic is coded in this theory so its Turing degree must at least be the ωth iteration
of the Turing jump - but is that sufficient?

There are no answers. In the comments Emil Jeřábek notes that ℂ_exp expanded by a predicate for
ℝ is equivalent to full second-order arithmetic and that it is open whether ℝ is (parametrically)
definable in ℂ_exp, so the answer most likely depends on properties of the theory beyond current
knowledge; he also finds it plausible that the computable complex numbers form an elementary
substructure (the asker observes that definability of ℝ would rule this out).

## What `main` states

`main` asserts the positive answer: the complete first-order theory of
ℂ_exp = (ℂ, +, ·, -, 0, 1, exp) is Turing equivalent to true arithmetic, the complete theory of
(ℕ, +, ·, 0, 1). By Post's theorem true arithmetic has Turing degree 0^(ω) (the truth of Σ_n
sentences is computable from 0^(n) uniformly in n, and 0^(n) is arithmetically definable
uniformly in n), so `main` says that the Turing degree of Th(ℂ_exp) is exactly 0^(ω).
A disproof of `main` answers no.

One half is known, as the question records: ℤ is defined in ℂ_exp without parameters by
x ∈ ℤ ↔ ∀ y, exp y = 1 → exp (x · y) = 1 (the kernel of exp is 2πiℤ), and ℕ is the set of
sums of four squares of integers, so relativizing quantifiers to ℕ turns every arithmetic
sentence, computably, into a sentence about ℂ_exp with the same truth value. Hence true
arithmetic is computable from Th(ℂ_exp), and `main` is equivalent to the open half: Th(ℂ_exp)
is computable from true arithmetic. If ℝ were definable without parameters in ℂ_exp, Th(ℂ_exp)
would compute true second-order arithmetic and `main` would fail.

## Modelling choices

* The language of exponential rings has the ring symbols +, · (binary), - (unary), 0, 1
  (constants), as in Mathlib's `Language.ring`, and one unary function symbol exp. It has no
  relation symbols (equality is part of first-order logic). ℂ interprets the symbols by its
  field operations and `Complex.exp`. Dropping the definable symbols -, 0, 1 (y = -x iff
  x + y = 0; 0 is the unique x with x + x = x; 1 = exp 0) gives a theory of the same Turing
  degree, since sentences translate computably in both directions.
* True arithmetic is the complete theory of (ℕ, +, ·, 0, 1) in the language with these four
  function symbols. The other usual choices (adding the successor or ≤, or dropping 0 and 1)
  give the same degree.
* A theory is identified with the set of Gödel numbers of its sentences. The Gödel number of a
  sentence is Mathlib's encoding of it as a list of symbols (`BoundedFormula.listEncode`),
  followed by Mathlib's `Encodable` numbering of lists, with the function symbols numbered
  explicitly (+, ·, -, 0, 1, exp as 0 to 5; +, ·, 0, 1 as 0 to 3). This is the convention of
  `statements/wp-decidable.lean` and `statements/mo-224661.lean`. The numbering is injective,
  the set of codes of sentences is decidable, and it translates computably to and from any
  standard Gödel numbering, so the Turing degree does not depend on it.
* Turing reducibility and equivalence are Mathlib's `TuringReducible` and `TuringEquivalent`
  (oracle computability `RecursiveIn`), applied to the characteristic functions of these sets
  of numbers: value 1 on codes of true sentences, 0 on all other numbers (including numbers
  that code no sentence).
* Mathlib has no Turing jump, so true arithmetic stands in for 0^(ω), as explained above (the
  site's statement also describes 0^(ω) as the degree of true arithmetic).
-/

namespace OMA.S_mo_201594

open FirstOrder Language

/-- The function symbols of the language of exponential rings: the ring symbols `+`, `·`
(binary), `-` (unary), `0`, `1` (constants), as in Mathlib's `Language.ring`, and the unary
symbol `exp`. -/
inductive ExpRingFunc : ℕ → Type
  | add : ExpRingFunc 2
  | mul : ExpRingFunc 2
  | neg : ExpRingFunc 1
  | zero : ExpRingFunc 0
  | one : ExpRingFunc 0
  | exp : ExpRingFunc 1

/-- The language of exponential rings. It has no relation symbols; equality is part of
first-order logic. -/
def expRingLanguage : Language := ⟨ExpRingFunc, fun _ => Empty⟩

/-- `ℂ_exp`: the complex numbers with the field operations and the complex exponential. -/
noncomputable instance : expRingLanguage.Structure ℂ where
  funMap
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .neg, x => -x 0
    | .zero, _ => 0
    | .one, _ => 1
    | .exp, x => Complex.exp (x 0)
  RelMap r := Empty.elim r

/-- The function symbols `+`, `·`, `-`, `0`, `1`, `exp` are numbered `0` to `5` (the ring
symbols in the order of `statements/wp-decidable.lean`). -/
instance : Encodable (Σ n, expRingLanguage.Functions n) where
  encode
    | ⟨_, .add⟩ => 0
    | ⟨_, .mul⟩ => 1
    | ⟨_, .neg⟩ => 2
    | ⟨_, .zero⟩ => 3
    | ⟨_, .one⟩ => 4
    | ⟨_, .exp⟩ => 5
  decode
    | 0 => some ⟨2, .add⟩
    | 1 => some ⟨2, .mul⟩
    | 2 => some ⟨1, .neg⟩
    | 3 => some ⟨0, .zero⟩
    | 4 => some ⟨0, .one⟩
    | 5 => some ⟨1, .exp⟩
    | _ => none
  encodek := by
    rintro ⟨_, f⟩
    cases f <;> rfl

/-- There are no relation symbols. -/
instance : Encodable (Σ n, expRingLanguage.Relations n) :=
  ⟨fun r => Empty.elim r.2, fun _ => none, fun r => Empty.elim r.2⟩

/-- The function symbols of the language of arithmetic: `+`, `·` (binary), `0`, `1`
(constants). -/
inductive ArithFunc : ℕ → Type
  | add : ArithFunc 2
  | mul : ArithFunc 2
  | zero : ArithFunc 0
  | one : ArithFunc 0

/-- The language of arithmetic. It has no relation symbols. -/
def arithLanguage : Language := ⟨ArithFunc, fun _ => Empty⟩

/-- The standard model `(ℕ, +, ·, 0, 1)`. -/
instance : arithLanguage.Structure ℕ where
  funMap
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .zero, _ => 0
    | .one, _ => 1
  RelMap r := Empty.elim r

/-- The function symbols `+`, `·`, `0`, `1` are numbered `0`, `1`, `2`, `3`. -/
instance : Encodable (Σ n, arithLanguage.Functions n) where
  encode
    | ⟨_, .add⟩ => 0
    | ⟨_, .mul⟩ => 1
    | ⟨_, .zero⟩ => 2
    | ⟨_, .one⟩ => 3
  decode
    | 0 => some ⟨2, .add⟩
    | 1 => some ⟨2, .mul⟩
    | 2 => some ⟨0, .zero⟩
    | 3 => some ⟨0, .one⟩
    | _ => none
  encodek := by
    rintro ⟨_, f⟩
    cases f <;> rfl

/-- There are no relation symbols. -/
instance : Encodable (Σ n, arithLanguage.Relations n) :=
  ⟨fun r => Empty.elim r.2, fun _ => none, fun r => Empty.elim r.2⟩

/-- The Gödel number of a sentence: Mathlib's encoding of the sentence as a list of symbols
(`BoundedFormula.listEncode`), followed by Mathlib's numbering of lists (`Encodable`). -/
def sentenceCode {L : Language} [Encodable (Σ n, L.Functions n)]
    [Encodable (Σ n, L.Relations n)] (φ : L.Sentence) : ℕ :=
  Encodable.encode φ.listEncode

/-- The complete first-order theory of `M` as a set of natural numbers: the Gödel numbers of
the sentences true in `M`. -/
def theoryCodes (L : Language) [Encodable (Σ n, L.Functions n)]
    [Encodable (Σ n, L.Relations n)] (M : Type) [L.Structure M] : Set ℕ :=
  sentenceCode '' L.completeTheory M

open Classical in
/-- The characteristic function of a set of natural numbers, as a total oracle (Mathlib's
Turing reducibility compares partial functions `ℕ →. ℕ`): value `1` on members of the set and
`0` on all other numbers. -/
noncomputable def charFun (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (if n ∈ A then 1 else 0)

/-- The positive answer: the complete theory of `ℂ_exp = (ℂ, +, ·, -, 0, 1, exp)` is Turing
equivalent to true arithmetic `Th(ℕ, +, ·, 0, 1)`, that is, its Turing degree is exactly
`0^(ω)`. (True arithmetic is known to be computable from the theory of `ℂ_exp`.) -/
theorem main :
    TuringEquivalent (charFun (theoryCodes expRingLanguage ℂ))
      (charFun (theoryCodes arithLanguage ℕ)) := by
  sorry

end OMA.S_mo_201594

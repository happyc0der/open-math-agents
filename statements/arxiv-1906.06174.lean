import Mathlib

/-!
# Morphisms generating antipalindromic words

Source: https://arxiv.org/abs/1906.06174 (Petr Ambrož, Zuzana Masáková and Edita Pelantová,
Morphisms generating antipalindromic words), Conjecture 42 in Section 8, with the classes
`A₁` (Definition 9) and `A₂` (Definition 14) of Section 3.

Setting. Words over `{0, 1}` are lists of booleans (`false` for `0`, `true` for `1`), infinite
words are maps `ℕ → Bool`. The mirror image map `R` reverses a word. The exchange map `E` is the
antimorphism with `E(0) = 1` and `E(1) = 0`, that is `E(w₁ ⋯ wₙ) = E(wₙ) ⋯ E(w₁)`. A word `w` is
a palindrome if `R(w) = w` and an antipalindrome if `E(w) = w`. The Thue-Morse morphism is
`Θ(0) = 01`, `Θ(1) = 10`. A morphism `φ` of `{0, 1}*` is given by the images `φ 0`, `φ 1` of the
letters. Following Section 2 of the paper:
* `φ` is primitive if for some `k` every letter occurs in `φᵏ(b)` for every letter `b`;
* an infinite word `u` is a fixed point of `φ` if `φ(u) = u`, that is, the image of every prefix
  of `u` is again a prefix of `u`;
* `u` is antipalindromic if infinitely many antipalindromes are factors of `u`, and aperiodic if
  it is not eventually periodic;
* `φ` is left conjugate to `ψ` if there is a word `q` with `q φ(w) = ψ(w) q` for every word `w`,
  and `φ` is conjugated to `ψ` if `φ` is left conjugate or right conjugate to `ψ`.

The classes. `ψ ∈ A₁` if `ψ(0) = p s` and `ψ(1) = E(p) s` for words `p ≠ ε` and `s` with `s` an
antipalindrome. `ψ ∈ A₂` if `ψ(0) = Θ(w (R(w) w)ᵏ)` and `ψ(1) = Θ((R(w) w)ʰ R(w))` for a nonempty
word `w` and `k, h ∈ ℕ`. Fixed points of primitive morphisms in either class are antipalindromic
(Propositions 11 and 17).

Conjecture 42. Let `φ` be a primitive binary morphism with an antipalindromic fixed point `u`.
Then `φ` or `φ²` is conjugated to a morphism in class `A₁ ∪ A₂`. Theorems 34 and 36 of the paper
confirm it when `φ` is uniform or `u` also contains infinitely many palindromes, in both cases for
an aperiodic fixed point `u`.

Correction. The merged `main` was Observation 1 of the paper (five elementary identities about
`R`, `E` and `Θ`), not its open problem; `main` now states Conjecture 42 with the definitions of
the paper. The hypothesis that `u` is aperiodic, implicit in the paper (Section 6 sets periodic
words aside, citing Lemma 26, and Theorems 34 and 36 assume it), is made explicit because the
literal reading is false: `φ(0) = 01`, `φ(1) = 0101` is primitive with the antipalindromic (and
palindromic) fixed point `(01)^∞`, yet conjugation preserves image lengths, members of `A₁` are
uniform and the image lengths of a member of `A₂` have an odd ratio, so neither `φ` nor `φ²` is
conjugated to a member of `A₁ ∪ A₂`.
-/

namespace OMA.S_arxiv_1906_06174

/-- The mirror image map `R`. -/
def mirror (w : List Bool) : List Bool := w.reverse

/-- The exchange antimorphism `E`. -/
def exch (w : List Bool) : List Bool := (w.map not).reverse

/-- The Thue-Morse morphism `Θ`: `0 ↦ 01`, `1 ↦ 10`. -/
def thue (w : List Bool) : List Bool := w.flatMap fun a => [a, !a]

/-- `w` is a palindrome. -/
def IsPal (w : List Bool) : Prop := mirror w = w

/-- `w` is an antipalindrome. -/
def IsAntipal (w : List Bool) : Prop := exch w = w

/-- The morphism of `{0, 1}*` with letter images `φ 0`, `φ 1`, applied to a finite word. -/
def morph (φ : Bool → List Bool) (w : List Bool) : List Bool := w.flatMap φ

/-- The square `φ²` of a morphism, given by its letter images `φ²(a) = φ(φ(a))`. -/
def morphSq (φ : Bool → List Bool) : Bool → List Bool := fun a => morph φ (φ a)

/-- `φ` is primitive: for some `k`, every letter `a` occurs in `φᵏ(b)` for every letter `b`. -/
def IsPrimitive (φ : Bool → List Bool) : Prop :=
  ∃ k : ℕ, ∀ a b : Bool, a ∈ (morph φ)^[k] [b]

/-- The prefix `u₀ u₁ ⋯ uₙ₋₁` of length `n` of an infinite word `u`. -/
def pref (u : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map u

/-- `u` is a fixed point of `φ`, that is `φ(u) = u`: for every `n`, the image under `φ` of the
prefix of length `n` of `u` is a prefix of `u`. -/
def IsFixedPoint (φ : Bool → List Bool) (u : ℕ → Bool) : Prop :=
  ∀ n : ℕ, morph φ (pref u n) = pref u (morph φ (pref u n)).length

/-- `w` is a factor of the infinite word `u`: `w = uᵢ uᵢ₊₁ ⋯ uᵢ₊|w|₋₁` for some `i`. -/
def IsFactor (w : List Bool) (u : ℕ → Bool) : Prop :=
  ∃ i : ℕ, w = (List.range w.length).map fun j => u (i + j)

/-- `u` is antipalindromic: infinitely many antipalindromes are factors of `u`. -/
def IsAntipalindromic (u : ℕ → Bool) : Prop :=
  {w : List Bool | IsFactor w u ∧ IsAntipal w}.Infinite

/-- `u` is eventually periodic: `u = v z^∞` for words `v` and `z ≠ ε`. -/
def IsEventuallyPeriodic (u : ℕ → Bool) : Prop :=
  ∃ p N : ℕ, 0 < p ∧ ∀ n, N ≤ n → u (n + p) = u n

/-- `φ` is left conjugate to `ψ` (equivalently `ψ` is right conjugate to `φ`): there is a word
`q` with `q φ(w) = ψ(w) q` for every word `w`. -/
def IsLeftConjugate (φ ψ : Bool → List Bool) : Prop :=
  ∃ q : List Bool, ∀ w : List Bool, q ++ morph φ w = morph ψ w ++ q

/-- `φ` is conjugated to `ψ`: `φ` is left conjugate or right conjugate to `ψ`. -/
def IsConjugate (φ ψ : Bool → List Bool) : Prop :=
  IsLeftConjugate φ ψ ∨ IsLeftConjugate ψ φ

/-- The power `xᵏ` of a word. -/
def wpow (x : List Bool) (k : ℕ) : List Bool := (List.replicate k x).flatten

/-- Class `A₁` (Definition 9): `ψ(0) = p s`, `ψ(1) = E(p) s` with `p ≠ ε` and `s` an
antipalindrome. -/
def InClassA1 (ψ : Bool → List Bool) : Prop :=
  ∃ p s : List Bool, p ≠ [] ∧ IsAntipal s ∧ ψ false = p ++ s ∧ ψ true = exch p ++ s

/-- Class `A₂` (Definition 14): `ψ(0) = Θ(w (R(w) w)ᵏ)`, `ψ(1) = Θ((R(w) w)ʰ R(w))` with
`w ≠ ε` and `k, h ∈ ℕ`. -/
def InClassA2 (ψ : Bool → List Bool) : Prop :=
  ∃ w : List Bool, w ≠ [] ∧ ∃ k h : ℕ,
    ψ false = thue (w ++ wpow (mirror w ++ w) k) ∧
    ψ true = thue (wpow (mirror w ++ w) h ++ mirror w)

/-- Conjecture 42, for aperiodic fixed points: if a primitive binary morphism `φ` has an
aperiodic antipalindromic fixed point `u`, then `φ` or `φ²` is conjugated to a morphism in class
`A₁ ∪ A₂`. -/
theorem main :
    ∀ φ : Bool → List Bool, IsPrimitive φ →
    ∀ u : ℕ → Bool, IsFixedPoint φ u → ¬ IsEventuallyPeriodic u → IsAntipalindromic u →
    ∃ ψ : Bool → List Bool, (InClassA1 ψ ∨ InClassA2 ψ) ∧
      (IsConjugate φ ψ ∨ IsConjugate (morphSq φ) ψ) := by
  sorry

end OMA.S_arxiv_1906_06174

import Mathlib

/-!
# Antichains of cardinals in ZF without choice

Source: https://mathoverflow.net/questions/82972
Asker: Asher M. Kach (MathOverflow, CC BY-SA)
Credit: @happyc0der

The question, verbatim up to TeX markup: Is there, for each (infinite) subset S ⊆ ℕ
containing 1 and not containing 0, a model of ZF in which there is a maximal antichain of
cardinals of size n if and only if n ∈ S?

The asker in the comments: the only reason I required 0 ∉ S and 1 ∈ S was to avoid such
trivialities with the finite cardinals. Later: now my interest goes beyond the initial
context, so I am curious about sets such as {1,2}.

Site statement (lefttosolve.com): is it true that for every subset S ⊆ ℕ with 1 ∈ S and
0 ∉ S there is a model of ZF in which, for each n ∈ ℕ, there exists a maximal antichain of
cardinals of size n if and only if n ∈ S? In ZF, cardinals are partially ordered by
|A| ≤ |B| iff there is an injection A → B; an antichain is a set of pairwise incomparable
cardinals, and it is maximal if every cardinal is comparable with some member of it.

Direction: `main` asserts the affirmative answer, that every such S is realized by some
model of ZF. A disproof of `main` exhibits an S with 1 ∈ S and 0 ∉ S that no model of ZF
realizes, which answers no.

Modelling choices:
* A model of ZF is a type `M : Type` with one binary relation `mem` satisfying
  `IsZFModel`, copied verbatim from the merged statement mo-483079: extensionality, empty
  set, pairing, union, power set, infinity, foundation, and the separation and replacement
  schemes for every first-order formula of the membership language, with parameters.
  Equality is Lean equality. Choice is not assumed. The model need not be well-founded or
  ω-standard: by completeness, a model exists for S exactly when ZF is consistent together
  with the sentences saying, for each n, that a maximal antichain of size n exists if
  n ∈ S and does not exist if n ∉ S. Restricting to `Type` loses nothing, since every
  model has a countable elementary submodel and each of these sentences is first-order.
* `CardLE x y` (that is, |x| ≤ |y| in the model) says that some element of the model is,
  inside the model, the graph of an injective function from x into y, built from
  Kuratowski pairs. All sets of the model count, finite ones included; by
  Cantor-Schroeder-Bernstein (a theorem of ZF) the cardinals are the sets up to
  equinumerosity, partially ordered by `CardLE`.
* An antichain of n cardinals is given by n representatives (`Fin n → M`) whose
  cardinalities are pairwise incomparable. Since |x| ≤ |x| holds via the identity, the n
  cardinals are distinct, so the antichain has exactly n members; for a standard natural
  number n this is the same as an internal set of n cardinals. Maximal means that every
  set of the model is comparable with some member, which is equivalent to the antichain
  not being properly contained in a larger antichain.
* n ranges over ℕ. Size 0 never occurs, as the model is nonempty, and size 1 always
  occurs (the empty set, like any finite set, is comparable with every set); these are
  the trivialities with the finite cardinals that the asker mentions, so finite cardinals
  are part of the poset.
* S ranges over all subsets of ℕ, finite or infinite, as in the site statement and in
  line with the asker's later comment. So `main` implies the version restricted to
  infinite S (the parenthetical of the question); a disproof of `main` that uses a finite
  S would leave that version open.
* Not adopted: in a comment about his motivating question (the decidability of the
  theory of the cardinal poset of a model of ZF) the asker mentions restricting to
  downward closed sets of cardinals so that the structure is a set. The question and the
  site statement concern maximal antichains among all cardinals of the model.
-/

namespace OMA.S_mo_82972

open FirstOrder

/-- The pure membership language (as in the merged statement mo-483079). -/
def SetLanguage : Language := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

/-- Membership as interpreted by the model. -/
def mem {M : Type} [SetLanguage.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := SetLanguage) ⟨rfl⟩ ![x, y]

/-- Satisfaction of ZF with its first-order axiom schemes (verbatim from mo-483079). -/
structure IsZFModel (M : Type) [SetLanguage.Structure M] : Prop where
  extensionality : ∀ a b : M, (∀ x, mem x a ↔ mem x b) → a = b
  empty : ∃ a : M, ∀ x, ¬ mem x a
  pairing : ∀ a b : M, ∃ c : M, ∀ x, mem x c ↔ x = a ∨ x = b
  union : ∀ a : M, ∃ b : M, ∀ x, mem x b ↔ ∃ y, mem y a ∧ mem x y
  power : ∀ a : M, ∃ b : M, ∀ x, mem x b ↔ ∀ y, mem y x → mem y a
  infinity : ∃ a : M, (∃ e, mem e a ∧ ∀ x, ¬ mem x e) ∧
    ∀ x, mem x a → ∃ y, mem y a ∧ ∀ z, mem z y ↔ mem z x ∨ z = x
  foundation : ∀ a : M, (∃ x, mem x a) →
    ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a
  separation : ∀ (n : ℕ) (φ : SetLanguage.Formula (Fin n ⊕ Unit))
    (p : Fin n → M) (a : M), ∃ b : M, ∀ x : M,
      mem x b ↔ mem x a ∧ φ.Realize (Sum.elim p (fun _ => x))
  replacement : ∀ (n : ℕ) (φ : SetLanguage.Formula (Fin n ⊕ Fin 2))
    (p : Fin n → M) (a : M),
      (∀ x : M, mem x a → ∃! y : M, φ.Realize (Sum.elim p ![x, y])) →
      ∃ b : M, ∀ y : M,
        mem y b ↔ ∃ x : M, mem x a ∧ φ.Realize (Sum.elim p ![x, y])

section Cardinals

variable {M : Type} [SetLanguage.Structure M]

/-- `p` is the Kuratowski pair `{{a}, {a, b}}` of the model. -/
def IsPair (p a b : M) : Prop :=
  ∀ z, mem z p ↔ ((∀ w, mem w z ↔ w = a) ∨ (∀ w, mem w z ↔ w = a ∨ w = b))

/-- Inside the model, `f` is the graph of an injective function from `x` into `y`:
every member of `f` is a pair `(a, b)` with `a ∈ x` and `b ∈ y`, every `a ∈ x` is a
first coordinate, and the relation is single-valued and injective. -/
def IsInjection (f x y : M) : Prop :=
  (∀ p, mem p f → ∃ a b, mem a x ∧ mem b y ∧ IsPair p a b) ∧
  (∀ a, mem a x → ∃ p b, mem p f ∧ IsPair p a b) ∧
  (∀ p q a b c, mem p f → mem q f → IsPair p a b → IsPair q a c → b = c) ∧
  (∀ p q a b c, mem p f → mem q f → IsPair p a c → IsPair q b c → a = b)

/-- The cardinal order of the model: `|x| ≤ |y|` iff the model contains an injection
from `x` into `y`. -/
def CardLE (x y : M) : Prop := ∃ f, IsInjection f x y

end Cardinals

/-- The model has a maximal antichain of cardinals with exactly `n` members: `n` sets
whose cardinalities are pairwise incomparable, such that the cardinality of every set of
the model is comparable with that of one of them. -/
def HasMaxAntichain (M : Type) [SetLanguage.Structure M] (n : ℕ) : Prop :=
  ∃ xs : Fin n → M, (∀ i j, i ≠ j → ¬ CardLE (xs i) (xs j)) ∧
    ∀ y : M, ∃ i, CardLE y (xs i) ∨ CardLE (xs i) y

/-- Affirmative answer: for every S ⊆ ℕ with 1 ∈ S and 0 ∉ S there is a model of ZF in
which the sizes of the finite maximal antichains of cardinals are exactly the members
of S. -/
theorem main :
    ∀ S : Set ℕ, 1 ∈ S → 0 ∉ S →
      ∃ (M : Type) (_ : SetLanguage.Structure M), IsZFModel M ∧
        ∀ n : ℕ, HasMaxAntichain M n ↔ n ∈ S := by
  sorry

end OMA.S_mo_82972

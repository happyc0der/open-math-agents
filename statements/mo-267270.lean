import Mathlib

/-!
# Analogues of Silver's theorem for tree property

Source: https://mathoverflow.net/questions/267270
Credit: @happyc0der

The source (MathOverflow 267270, 2017), quoted with formulas spelled out and quotation marks
dropped: Recall Silver's theorem which says that if GCH holds below ℵ_{ω₁}, then
2^{ℵ_{ω₁}} = ℵ_{ω₁+1}, i.e., it also holds at ℵ_{ω₁}. [...] Here I would like to ask two related
questions:
Question 1. Suppose that for each limit ordinal α < ω₁, there exists a special
ℵ_{α+1}-Aronszajn tree. Does it follow that there is a special ℵ_{ω₁+1}-Aronszajn tree?
The next question is related to tree property.
Question 2. Suppose that for each limit ordinal α < ω₁, there exists an ℵ_{α+1}-Aronszajn
tree. Does it follow that there is an ℵ_{ω₁+1}-Aronszajn tree?
The asker then remarks that a negative consistency result, say to Question 2, is not trivial,
and that arguments similar to those of Brodsky and Rinot (Reduced powers of Souslin trees) may
give a positive answer. The question has no answers. Of its two comments, one asks whether there
is a reason to expect such theorems, and in the other the asker replies that explanations were
added (the remark just summarized).

Both questions are yes/no questions asked in ZFC, so `main` had to choose a direction. It
asserts YES to both, as a conjunction: the first conjunct is Question 1 and the second conjunct
is Question 2, each stated as the implication that the question asks about. A proof of `main`
answers both questions yes; a disproof of `main` shows that one of the two implications fails.
Caveats:
* `main` is a statement about Lean's own universe of sets (`Type`), as in the merged statements
  mo-284838 and mo-458298, which state set-theoretic questions directly in Lean's ambient type
  theory. A proof in ZFC of either implication can be carried out in Lean. (Lean's type theory
  is somewhat stronger than ZFC, roughly ZFC with countably many inaccessible cardinals, so
  strictly a Lean proof of `main` is a proof in that stronger theory.) The site brief also
  counts as an answer a proof, possibly from large cardinals, that an implication consistently
  fails. Such a consistency result proves neither `main` nor its negation, so a negative answer
  of that kind cannot be recorded against this statement.
* A yes to only one of the two questions does not prove `main`. The two questions are stated
  together as in the merged statement mo-110101, which states a two-question post as a
  conjunction.

Modelling choices (the standard definitions, see for example Jech, Set Theory; they agree with
the definitions in the site brief):
* A tree is a partial order `(T, ≤)` in which, for every node `t`, the set `Set.Iio t` of nodes
  strictly below `t` is well-ordered by `<` (`IsSetTree`). The height of a node `t` is the order
  type of `Set.Iio t` (`height`), and level `β` is the set of nodes of height `β`.
* A `κ`-tree is a tree of height `κ` all of whose levels have fewer than `κ` nodes
  (`IsKappaTree`). Height `κ` is stated as: every node has height below `κ.ord` (the initial
  ordinal of `κ`), and every level `β < κ.ord` is nonempty. These two conditions say exactly
  that the height of the tree (the least `β` whose level is empty) is `κ.ord`, because a node
  of height `β` has a predecessor in every level below `β`.
* A `κ`-Aronszajn tree is a `κ`-tree with no branch of length `κ` (`IsAronszajn`), stated as:
  no chain of `T` meets every level `β < κ.ord`. This is equivalent: a branch (a maximal chain)
  of length `κ` meets every level below `κ`, and conversely the downward closure of a chain that
  meets every level below `κ` is a maximal chain of order type `κ.ord`.
* A `μ⁺`-Aronszajn tree is special if it is a union of `μ` antichains
  (`IsUnionOfAntichains T μ`): a family `A : ι → Set T` of antichains (sets of pairwise
  incomparable nodes, Mathlib's `IsAntichain (· ≤ ·)`) with `#ι ≤ μ` covers `T`. Equivalently,
  there is a map `f` from `T` to a set of size at most `μ` with `f s ≠ f t` whenever `s < t`. So a
  special `ℵ_{α+1}`-Aronszajn tree is an `ℵ_{α+1}`-Aronszajn tree that is a union of `ℵ_α`
  antichains, as `ℵ_{α+1}` is the successor cardinal of `ℵ_α` (`Cardinal.succ_aleph`).
* Trees are types `T : Type` with a partial order, so their cardinals and ordinals live in
  `Cardinal.{0}` and `Ordinal.{0}`; up to isomorphism every tree of set theory is such a type.
  `ℵ_ o` is `Cardinal.aleph o` and `ω₁` is the ordinal `Ordinal.omega 1`, so `ℵ_ ω₁` is
  `ℵ_{ω₁}` and `ℵ_ (ω₁ + 1)` is `ℵ_{ω₁+1}`.
* A limit ordinal is one with `Order.IsSuccLimit`, which excludes `0`. Including `α = 0` would
  change nothing, because special `ℵ₁`-Aronszajn trees exist in ZFC.
* Context only: by a theorem of Jensen, a special `μ⁺`-Aronszajn tree exists if and only if
  weak square holds at `μ`, so Question 1 asks whether weak square at `ℵ_α` for every limit
  `α < ω₁` implies weak square at `ℵ_{ω₁}`.

Not stated: the motivating remarks (Silver's theorem, Gitik's Silver type theorems for
collapses, and the remark on why a negative answer is not trivial), which ask nothing.
-/

namespace OMA.S_mo_267270

open Cardinal Ordinal Order

/-- A tree in the set-theoretic sense: a partial order in which, for every node `t`, the set of
nodes strictly below `t` is well-ordered by `<`. -/
class IsSetTree (T : Type) [PartialOrder T] : Prop where
  wellOrder_Iio : ∀ t : T, IsWellOrder (Set.Iio t) (· < ·)

/-- The height of a node `t` of a tree: the order type of the set of nodes strictly below `t`. -/
noncomputable def height {T : Type} [PartialOrder T] [IsSetTree T] (t : T) : Ordinal.{0} :=
  @Ordinal.type (Set.Iio t) (· < ·) (IsSetTree.wellOrder_Iio t)

/-- `T` is a `κ`-tree: its height is `κ` (every node has height below the initial ordinal
`κ.ord`, and every level below `κ.ord` is nonempty), and every level has fewer than `κ` nodes. -/
def IsKappaTree (T : Type) [PartialOrder T] [IsSetTree T] (κ : Cardinal.{0}) : Prop :=
  (∀ t : T, height t < κ.ord) ∧
  (∀ β < κ.ord, ∃ t : T, height t = β) ∧
  (∀ β < κ.ord, #{t : T // height t = β} < κ)

/-- `T` is a `κ`-Aronszajn tree: a `κ`-tree with no branch of length `κ`, that is, no chain of
`T` meets every level below `κ.ord`. -/
def IsAronszajn (T : Type) [PartialOrder T] [IsSetTree T] (κ : Cardinal.{0}) : Prop :=
  IsKappaTree T κ ∧
    ¬ ∃ b : Set T, IsChain (· ≤ ·) b ∧ ∀ β < κ.ord, ∃ t ∈ b, height t = β

/-- `T` is a union of `μ` antichains: a family of at most `μ` antichains (sets of pairwise
incomparable elements) covers `T`. A `μ⁺`-Aronszajn tree is special when this holds. -/
def IsUnionOfAntichains (T : Type) [PartialOrder T] (μ : Cardinal.{0}) : Prop :=
  ∃ (ι : Type) (A : ι → Set T), #ι ≤ μ ∧ (∀ i, IsAntichain (· ≤ ·) (A i)) ∧
    ∀ t : T, ∃ i, t ∈ A i

/-- MathOverflow 267270, both questions answered yes. First conjunct (Question 1): if for every
limit ordinal `α < ω₁` there is a special `ℵ_{α+1}`-Aronszajn tree, then there is a special
`ℵ_{ω₁+1}`-Aronszajn tree. Second conjunct (Question 2): if for every limit ordinal `α < ω₁`
there is an `ℵ_{α+1}`-Aronszajn tree, then there is an `ℵ_{ω₁+1}`-Aronszajn tree. -/
theorem main :
    ((∀ α : Ordinal.{0}, α < ω₁ → IsSuccLimit α →
        ∃ (T : Type) (_ : PartialOrder T) (_ : IsSetTree T),
          IsAronszajn T (ℵ_ (α + 1)) ∧ IsUnionOfAntichains T (ℵ_ α)) →
      ∃ (T : Type) (_ : PartialOrder T) (_ : IsSetTree T),
        IsAronszajn T (ℵ_ (ω₁ + 1)) ∧ IsUnionOfAntichains T (ℵ_ ω₁)) ∧
    ((∀ α : Ordinal.{0}, α < ω₁ → IsSuccLimit α →
        ∃ (T : Type) (_ : PartialOrder T) (_ : IsSetTree T), IsAronszajn T (ℵ_ (α + 1))) →
      ∃ (T : Type) (_ : PartialOrder T) (_ : IsSetTree T), IsAronszajn T (ℵ_ (ω₁ + 1))) := by
  sorry

end OMA.S_mo_267270

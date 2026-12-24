import Mathlib

/-!
# Is every countably compact Hausdorff space Stäckel-compact?

arXiv 2207.13455 (Compactness and Symmetric Well Orders) calls a Hausdorff space `X`
Stäckel-compact if there is a linear ordering `≼` of `X` such that every non-empty closed
subset of `X` has a `≼`-least and a `≼`-greatest element (a topological version of Stäckel's
1907 characterization of finite sets). The paper shows that compact spaces are
Stäckel-compact and that Stäckel-compact spaces are countably compact (Propositions 3.2 and
3.3 of v3), and asks whether the second implication can be reversed: is every countably
compact Hausdorff space Stäckel-compact? This is the Question of Section 4 and Open
Question 1, which the paper calls the most significant question it leaves unsettled. The
paper proves it for scattered spaces of Cantor-Bendixson rank less than `ω₂` in ZFC
(Theorem 4.4) and for all scattered spaces under V = L (Theorem 5.3). This file states the
open direction: every countably compact Hausdorff space, that is, one in which every
countable open cover has a finite subcover, is Stäckel-compact. A disproof is a countably
compact Hausdorff space that is not Stäckel-compact.

Correction: the previous `main` stated the reverse implication, that every Stäckel-compact
Hausdorff space is countably compact. That is Proposition 3.3 of the paper and is listed as
known on the problem page, while the open question asks for the converse. The implication in
`main` is now reversed; both definitions are unchanged.
-/

namespace OMA.S_arxiv_2207_13455

universe u

/-- `X` is Stäckel-compact: some linear order `le` on `X` gives every non-empty closed set a
least and a greatest element. -/
def IsStackelCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ le : X → X → Prop, IsLinearOrder X le ∧ ∀ F : Set X, IsClosed F → F.Nonempty →
    (∃ a ∈ F, ∀ c ∈ F, le a c) ∧ (∃ b ∈ F, ∀ c ∈ F, le c b)

/-- `X` is countably compact: every countable open cover `U 0, U 1, …` has a finite
subcover `U 0, …, U (N - 1)`. -/
def IsCountablyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n) = Set.univ →
    ∃ N : ℕ, (⋃ n < N, U n) = Set.univ

/-- Every countably compact Hausdorff space is Stäckel-compact: the open converse of
Proposition 3.3 of arXiv 2207.13455 (its Open Question 1). -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
    IsCountablyCompact X → IsStackelCompact X := by sorry

end OMA.S_arxiv_2207_13455

import Mathlib

/-!
# Grundy number versus b-chromatic number of b-monotone graphs

Source: https://arxiv.org/abs/2003.14233

Manouchehr Zaker, *A Note Concerning the Grundy and b-Chromatic Number of
Graphs*, Conjecture (p. 4 of v1): there is a function `f` such that
`Γ(G) ≤ f (b(G))` for every b-monotone graph `G`, i.e. the family of b-monotone graphs is
`(Γ, b)`-bounded. Here `Γ(G)` is the Grundy number (the largest number of classes of a
Grundy colouring, equivalently the most colours First-Fit uses over all vertex orders) and
`b(G)` is the b-chromatic number (the largest number of colours of a colour-dominating
colouring). Graphs are finite simple graphs.

Correction: the previous version stated Proposition 1 of the paper (a sequential criterion
for `(Γ, b)`-boundedness) for an arbitrary type and two arbitrary functions to `ℕ`; it never
mentioned graphs, colourings or b-monotonicity and is an easy, already proved lemma, whereas
the problem is the open conjecture. The statement now defines the Grundy number, the
b-chromatic number and b-monotone graphs and states the conjecture itself, taking b-monotone
in the standard hereditary sense of Bonomo et al., as the problem statement does. The text of
the paper asks only `b(H) ≤ b(G)` for every induced subgraph `H` of `G`, a weaker condition
under which the conjecture is formally stronger.
-/

namespace OMA.S_arxiv_2003_14233

/-- A Grundy colouring of `G` with `k` colours: a partition of the vertex set into `k`
nonempty independent classes `c⁻¹(0), ..., c⁻¹(k-1)` such that, whenever `i < j`, every
vertex of class `j` has a neighbour in class `i`. -/
def IsGrundyColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  Function.Surjective c ∧ (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ v, ∀ i, i < c v → ∃ w, G.Adj v w ∧ c w = i

/-- The Grundy number `Γ(G)`: the largest number of classes of a Grundy colouring of `G`. -/
noncomputable def grundyNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ c : V → Fin k, IsGrundyColoring G c}

/-- A colour-dominating colouring (b-colouring) of `G` with `k` colours: a proper colouring
in which every colour class contains a vertex having a neighbour in every other class. -/
def IsBColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ i, ∃ v, c v = i ∧ ∀ j, j ≠ i → ∃ w, G.Adj v w ∧ c w = j

/-- The b-chromatic number `b(G)`: the largest number of colours of a b-colouring of `G`. -/
noncomputable def bChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ c : V → Fin k, IsBColoring G c}

/-- `G` is b-monotone (Bonomo et al.): `b(H₂) ≤ b(H₁)` for every induced subgraph `H₁` of `G`
and every induced subgraph `H₂` of `H₁`, the induced subgraphs being taken on vertex sets
`s₂ ⊆ s₁`. -/
def IsBMonotone {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ s₁ s₂ : Set V, s₂ ⊆ s₁ →
    bChromaticNumber (G.induce s₂) ≤ bChromaticNumber (G.induce s₁)

/-- Zaker's conjecture: the family of b-monotone graphs is `(Γ, b)`-bounded. -/
theorem main : ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsBMonotone G → grundyNumber G ≤ f (bChromaticNumber G) := by sorry

end OMA.S_arxiv_2003_14233

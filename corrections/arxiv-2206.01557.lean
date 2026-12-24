import Mathlib

namespace OMA.S_arxiv_2206_01557

/-- A finite simple graph, given on the vertex set `Fin n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- A class of finite graphs is hereditary when it contains every graph that embeds, as an
induced subgraph, into one of its members; in particular it is closed under isomorphism. -/
def IsHereditary (C : Set FinGraph) : Prop :=
  ∀ G H : FinGraph, Nonempty (G.2 ↪g H.2) → H ∈ C → G ∈ C

/-- A member of `C` with two constants `a` and `b`, as in the class `C` with exponent `2⁻` of
Section 3.2.2 of the paper, where the two vertices need not be distinct. -/
structure TwoConst (C : Set FinGraph) where
  n : ℕ
  G : SimpleGraph (Fin n)
  mem : (⟨n, G⟩ : FinGraph) ∈ C
  a : Fin n
  b : Fin n

/-- The order of `C` with two constants: an embedding of graphs (`↪g` is an induced embedding)
that sends the constants to the constants. -/
def TwoConstLE (C : Set FinGraph) (x y : TwoConst C) : Prop :=
  ∃ h : x.G ↪g y.G, h x.a = y.a ∧ h x.b = y.b

/-- A member of `C` with a labelling of its vertices by `Q`: the class `C · Q` of the paper. -/
structure Labelled (C : Set FinGraph) (Q : Type) where
  n : ℕ
  G : SimpleGraph (Fin n)
  mem : (⟨n, G⟩ : FinGraph) ∈ C
  label : Fin n → Q

/-- The order of `C · Q`: some embedding `h` of graphs has `label v ≤ label (h v)` for every
vertex `v`. -/
def LabelledLE (C : Set FinGraph) (Q : Type) [LE Q] (x y : Labelled C Q) : Prop :=
  ∃ h : x.G ↪g y.G, ∀ v, x.label v ≤ y.label (h v)

/-- The conjecture of Djamila Oudrar, Maurice Pouzet and Imed Zaguia, *Minimal prime ages, words
and permutation graphs* (https://arxiv.org/abs/2206.01557), from the abstract and Section 1: if a
hereditary class of finite graphs does not remain well-quasi-ordered when labels from a
well-quasi-ordered set are added to its graphs, then it is not well-quasi-ordered when just two
constants are added to each graph. It is stated in contrapositive form with the notions of
Section 3.2.2: if `C` is 2⁻-w.q.o. (its members with two constants form a w.q.o.), then `C` is
hereditary w.q.o. (`C · Q` is w.q.o. for every w.q.o. `Q`). Mathlib's `WellQuasiOrdered` asks that
every sequence have terms `i < j` with the `i`-th below the `j`-th. Labels range over
`Q : Type`, which loses nothing: a bad sequence of labelled graphs uses only countably many labels.

Correction: the previous `main` was Theorem 8 of the same paper (the bounds of the age of an
infinite periodic word of period `p` have length at most `p`), a proved lemma about words with no
graph in it, while the problem asks for the conjecture above on hereditary classes of graphs.
`main` is replaced by the conjecture, and the word definition `Occurs` by the definitions above. -/
theorem main :
    ∀ C : Set FinGraph, IsHereditary C → WellQuasiOrdered (TwoConstLE C) →
      ∀ (Q : Type) [Preorder Q], WellQuasiOrderedLE Q → WellQuasiOrdered (LabelledLE C Q) := by
  sorry

end OMA.S_arxiv_2206_01557

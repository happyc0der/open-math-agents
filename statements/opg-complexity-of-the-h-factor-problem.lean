import Mathlib

namespace OMA.S_opg_complexity_of_the_h_factor_problem

open scoped BigOperators

abbrev Alphabet := Computability.Γ'
abbrev CNF := List (List (ℕ × Bool))

def encodeNat (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit ++ [.comma]

def encodeList {α : Type} (encode : α → List Alphabet) (xs : List α) : List Alphabet :=
  encodeNat xs.length ++ xs.flatMap encode

def encodeCNF (formula : CNF) : List Alphabet :=
  encodeList (encodeList (fun lit => encodeNat lit.1 ++ [.bit lit.2])) formula

def Satisfiable (formula : CNF) : Prop :=
  ∃ assignment : ℕ → Bool,
    ∀ clause ∈ formula, ∃ literal ∈ clause, assignment literal.1 = literal.2

/-- A finite simple graph represented by its Boolean adjacency matrix. -/
structure GraphInput where
  order : ℕ
  adjacency : Fin order → Fin order → Bool
  symmetric : ∀ u v, adjacency u v = adjacency v u
  loopless : ∀ v, ¬ adjacency v v

def GraphInput.graph (G : GraphInput) : SimpleGraph (Fin G.order) :=
  SimpleGraph.mk' ⟨G.adjacency, G.symmetric, G.loopless⟩

def encodeGraph (G : GraphInput) : List Alphabet :=
  encodeNat G.order ++
    (List.ofFn fun u : Fin G.order =>
      List.ofFn fun v : Fin G.order => Computability.Γ'.bit (G.adjacency u v)).flatten

/-- A partition of the whole vertex set into copies of H as subgraphs. -/
def HasFactor {V : Type} (H : SimpleGraph V) (G : GraphInput) : Prop :=
  ∃ (t : ℕ) (label : Fin t × V ≃ Fin G.order),
    ∀ j u v, H.Adj u v → G.graph.Adj (label (j, u)) (label (j, v))

/-- A polynomial-time many-one reduction from CNF satisfiability whose outputs
satisfy the minimum-degree promise on both yes and no instances. -/
def DenseFactorNPHard {V : Type} (H : SimpleGraph V) (c : ℝ) : Prop :=
  ∃ reduce : CNF → GraphInput,
    Nonempty (Turing.TM2ComputableInPolyTime encodeCNF encodeGraph reduce) ∧
      ∀ formula,
        let G := reduce formula
        0 < G.order ∧
        (∀ v, c * (G.order : ℝ) ≤ ((G.graph.neighborSet v).ncard : ℝ)) ∧
        (Satisfiable formula ↔ HasFactor H G)

/-- The critical chromatic number (χ(H) - 1) |H| / (|H| - σ(H)) of a finite graph H,
where σ(H) is the smallest size of a colour class over all proper colourings of H
with χ(H) colours. -/
noncomputable def criticalChromaticNumber {V : Type} [Fintype V] (H : SimpleGraph V) : ℝ :=
  let k : ℕ := H.chromaticNumber.toNat
  let σ : ℕ := sInf {s : ℕ | ∃ (col : H.Coloring (Fin k)) (i : Fin k),
    (Finset.univ.filter fun v => col v = i).card = s}
  ((k : ℝ) - 1) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (σ : ℝ))

/-- Corrected: the earlier version stated only the known case of the question, Kühn and
Osthus (SODA 2006) Theorem 3.1, for cliques and for complete multipartite H whose second
smallest part has at least two vertices (the source says the answer is positive for cliques
and a few other graphs). The Open Problem Garden question asks this for every fixed graph H,
so main now covers every finite H with a connected component on at least 3 vertices (without
one the problem is polynomial even with no degree condition, by Hell and Kirkpatrick) and
every c with 0 < c < 1 - 1/χ_cr(H), the range of Theorem 3.1. For larger c the problem is
polynomial by Han and Treglown, and the boundary value c = 1 - 1/χ_cr(H) is not included. -/
theorem main :
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
      (∃ C : H.ConnectedComponent, 3 ≤ C.supp.ncard) →
      ∀ c : ℝ, 0 < c → c < 1 - (criticalChromaticNumber H)⁻¹ →
        DenseFactorNPHard H c := by
  sorry

end OMA.S_opg_complexity_of_the_h_factor_problem

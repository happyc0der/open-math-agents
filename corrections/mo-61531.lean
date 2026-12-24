import Mathlib

/-!
# Cubic graphs with a 2-factor whose cycles all have the same length

Source: https://mathoverflow.net/questions/61531
Credit: @romechenko

The question asks for vertex-disjoint cycles of equal cardinality that
together contain every vertex, that is, a 2-factor (a spanning 2-regular
subgraph) whose cycles all have the same length; a Hamiltonian cycle, the
connected 2-factor the question starts from, is the one-cycle case. The two
decision languages use cubic graphs and planar cubic bipartite graphs
respectively. NP-completeness uses polynomial-time many-one reductions of
Boolean strings.

Correction: the merged version only asked for two disjoint vertex sets of
the same size, each carrying some 2-regular subgraph, and required neither
that the cycles cover every vertex nor that they have equal lengths. Then
K4, which is Hamiltonian, was rejected, and every nonempty planar cubic
bipartite graph was accepted (two of its quadrilateral faces are vertex
disjoint), so that language was in P and main no longer asked the
question. PairedFactors now says what the source and the problem page say;
its name is kept because the merged reduction mo-61531.R1 refers to it.
-/

namespace OMA.S_mo_61531

def pairCode (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

def PolyTime {A : Type} (encode : A → List Bool) (f : List Bool → A) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id encode f)

def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (accept : List Bool → Bool),
    PolyTime (fun b => [b]) accept ∧
    ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ accept (pairCode x y) = true

def IsNPComplete (L : Set (List Bool)) : Prop :=
  InNP L ∧ ∀ K : Set (List Bool), InNP K →
    ∃ reduce : List Bool → List Bool, PolyTime id reduce ∧ ∀ x, x ∈ K ↔ reduce x ∈ L

noncomputable def graphCode {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

def Regular {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x, (G.neighborSet x).ncard = d

/-- `G` has a 2-factor whose cycles all have the same length: a spanning subgraph `F`
of `G` in which every vertex has exactly two neighbours, so that `F` is a set of
vertex-disjoint cycles covering every vertex, and in which all connected components
of `F` (its cycles) have the same number of vertices. -/
def PairedFactors {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ F : SimpleGraph (Fin n), F ≤ G ∧ Regular F 2 ∧
    ∀ u v : Fin n, {w | F.Reachable u w}.ncard = {w | F.Reachable v w}.ncard

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b → p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Bool, ∀ a b, G.Adj a b → f a ≠ f b

theorem main :
    IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
      Regular G 3 ∧ PairedFactors G} ∧
    IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
      Regular G 3 ∧ Planar G ∧ Bipartite G ∧ PairedFactors G} := by
  sorry

end OMA.S_mo_61531

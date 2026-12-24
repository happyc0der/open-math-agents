import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.ModelTheory.Semantics

/-!
# Elementary equivalence and cores of right-angled Artin groups

Source: https://arxiv.org/abs/2106.03782, Casals-Ruiz, Kazachkov and de la Nuez González,
Conjecture 1.1, restated as Conjecture 10.7. Use the closed-star definition of weak and redundant
vertices (Definitions 7.18 and 7.23). All vertex groups are infinite cyclic.

Correction: the core is now what is left after deleting redundant vertices one at a time until
none remains, as in the proof of Lemma 7.25; the earlier inclusion-maximal reading is not unique up
to isomorphism (K2 plus two isolated vertices has both K2 plus K1 and 2K1) and made main false for a
trivial reason. A redundancy witness must also span a subgraph that is not a join, since the proof
of Lemma 10.9 needs it to generate a directly indecomposable subgroup; without this the isolated
vertex of C4 plus K1 would be redundant and the conjecture would claim that F2 x F2 and its free
product with Z are elementarily equivalent, false already for universal sentences. main states
only the open direction (Conjecture 10.7); the converse is Corollary 10.6.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2106_03782

inductive GroupSymbol : ℕ → Type
  | one : GroupSymbol 0
  | inv : GroupSymbol 1
  | mul : GroupSymbol 2

def groupLanguage : FirstOrder.Language where
  Functions := GroupSymbol
  Relations := fun _ => Empty

local instance groupStructure (G : Type) [Group G] : groupLanguage.Structure G where
  funMap := fun {n} s =>
    match n, s with
    | _, .one => fun _ => 1
    | _, .inv => fun x => (x 0)⁻¹
    | _, .mul => fun x => x 0 * x 1
  RelMap := fun r _ => nomatch r

def relators {V : Type} (G : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ u v, G.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

abbrev RAAG {V : Type} (G : SimpleGraph V) := PresentedGroup (relators G)

def WitnessesLink {V : Type} (G : SimpleGraph V) (v : V) (W : Finset V) : Prop :=
  ∀ u : V, (∀ w ∈ W, u = w ∨ G.Adj w u) ↔ G.Adj v u

def Weak {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ W : Finset V, (∀ w ∈ W, ¬ G.Adj v w) ∧ WitnessesLink G v W

def Redundant {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  Weak G v ∧ ∃ W : Finset V, (∀ w ∈ W, w ≠ v) ∧ (G.induce (W : Set V))ᶜ.Connected ∧
    WitnessesLink G v W

def NoRedundant {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ a : A, ¬ Redundant (G.induce A) a

/-- One deletion step: `B` is `A` with one vertex removed that is redundant in `G.induce A`. -/
def RemoveStep {V : Type} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ v, ∃ hv : v ∈ A, Redundant (G.induce A) ⟨v, hv⟩ ∧ B = A \ {v}

def IsCore {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  Relation.ReflTransGen (RemoveStep G) Set.univ A ∧ NoRedundant G A

theorem main :
    ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
      (∃ (A : Set V) (B : Set W), IsCore G A ∧ IsCore H B ∧
          Nonempty ((G.induce A) ≃g (H.induce B))) →
        FirstOrder.Language.ElementarilyEquivalent groupLanguage (RAAG G) (RAAG H) := by
  sorry

end OMA.S_arxiv_2106_03782

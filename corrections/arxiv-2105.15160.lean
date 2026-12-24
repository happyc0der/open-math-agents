import Mathlib

namespace OMA.S_arxiv_2105_15160

/-- Truth values `f, u, t` of weak Kleene logic. -/
inductive K3 | f | u | t
  deriving DecidableEq

/-- Weak Kleene conjunction: `u` is absorbing, otherwise classical. -/
def K3.and : K3 → K3 → K3
  | .u, _ => .u
  | _, .u => .u
  | .t, .t => .t
  | _, _ => .f

/-- Weak Kleene disjunction: `u` is absorbing, otherwise classical. -/
def K3.or : K3 → K3 → K3
  | .u, _ => .u
  | _, .u => .u
  | .f, .f => .f
  | _, _ => .t

/-- Ferguson's nine-valued matrix `NC`: values `K × K`, `¬⟨v₀, v₁⟩ = ⟨v₁, v₀⟩`, designated values
`{t} × K`. The second coordinate behaves as a falsity value, so
`⟨v₀, v₁⟩ ∧ ⟨v₀', v₁'⟩ = ⟨v₀ ∧ v₀', v₁ ∨ v₁'⟩` and `⟨v₀, v₁⟩ ∨ ⟨v₀', v₁'⟩ = ⟨v₀ ∨ v₀', v₁ ∧ v₁'⟩`
(weak Kleene). These are the truth tables of `NC` printed in Tables 2 and 3 of the paper (for
example `ff ∧ ft = ft` and `ff ∨ ft = ff`); the displayed componentwise formulas in its
Section 1 have `∧`/`∨` in the second coordinate the wrong way round, and with them the stated
epimorphism would not exist. -/
abbrev NC := K3 × K3

def NC.neg (x : NC) : NC := (x.2, x.1)
def NC.and (x y : NC) : NC := (K3.and x.1 y.1, K3.or x.2 y.2)
def NC.or (x y : NC) : NC := (K3.or x.1 y.1, K3.and x.2 y.2)
def NC.des (x : NC) : Prop := x.1 = .t

/-- Formulas of the language of `AC`: propositional variables `p 0, p 1, …` combined with
negation, conjunction and disjunction. -/
inductive Formula
  | var (n : ℕ)
  | neg (φ : Formula)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)

/-- A logical matrix for the language of `AC` with truth values in `α`: operations interpreting
`¬`, `∧`, `∨`, together with a set of designated values. -/
structure LogicalMatrix (α : Type) where
  neg : α → α
  and : α → α → α
  or : α → α → α
  des : Set α

/-- The value of a formula in the matrix `M` under the valuation `v` of the variables. -/
def LogicalMatrix.eval {α : Type} (M : LogicalMatrix α) (v : ℕ → α) : Formula → α
  | .var n => v n
  | .neg φ => M.neg (M.eval v φ)
  | .and φ ψ => M.and (M.eval v φ) (M.eval v ψ)
  | .or φ ψ => M.or (M.eval v φ) (M.eval v ψ)

/-- Entailment in `M` by preservation of designated values: `φ` entails `ψ` in `M` iff every
valuation that gives `φ` a designated value gives `ψ` a designated value. -/
def LogicalMatrix.Ent {α : Type} (M : LogicalMatrix α) (φ ψ : Formula) : Prop :=
  ∀ v : ℕ → α, M.eval v φ ∈ M.des → M.eval v ψ ∈ M.des

/-- Ferguson's `NC` as a logical matrix. -/
def NC.mat : LogicalMatrix NC where
  neg := NC.neg
  and := NC.and
  or := NC.or
  des := {x | NC.des x}

/-- Open question at the end of Section 6 of Zach, *An epimorphism between Fine and Ferguson's
matrices for Angell's AC* (arXiv:2105.15160): does Angell's logic of analytic containment `AC`
have a characteristic matrix with fewer than nine truth values? `AC` is a system of first-degree
entailments `φ → ψ` between `¬, ∧, ∨`-formulas, and a matrix `M` characterizes it when `φ`
entails `ψ` in `M` exactly for the theorems `φ → ψ` of `AC`. By Ferguson's theorem, on which the
paper builds, these are the pairs with `φ` entailing `ψ` in `NC` (the paper refutes candidate
seven-valued matrices by countervaluations in `NC`), so `NC` serves as the reference. A matrix
with fewer than nine values is one on `Fin k` with `k < 9`. A proof answers yes, a disproof no.

Correction: the previous `main` stated the paper's proved theorem that `NC` is an epimorphic
image of Fine's sixteen-valued matrix `FC`, a known result and not the open question; `main` now
states the question itself, and the definitions of `FDE`, `AC₂` and `FC`, used only by the old
`main`, are removed. -/
theorem main :
    ∃ k : ℕ, k < 9 ∧ ∃ M : LogicalMatrix (Fin k),
      ∀ φ ψ : Formula, M.Ent φ ψ ↔ NC.mat.Ent φ ψ := by
  sorry

end OMA.S_arxiv_2105_15160

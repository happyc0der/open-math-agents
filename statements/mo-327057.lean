import Mathlib

/-!
# Finite axiomatizability and $\mathrm{PA^{top}}$

Source: https://mathoverflow.net/questions/327057 (Dmytro Taranovsky; CC BY-SA)
Credit: @happyc0der

The question, quoted from the source:
Is PA^top finitely axiomatizable? If not, does it have a finitely axiomatizable extension
(allowing new predicates but not new variable types) that has arbitrarily large finite models?

PA^top is Peano Arithmetic with the unboundedness of natural numbers replaced by existence of
the largest natural number. It consists of basic arithmetical axioms (with addition and
multiplication treated as predicates), existence of the largest number, and full induction.
The asker adds that PA^top implies a basic Sigma_k theory of numbers below N^k for every k,
where N is the largest number, so we do not expect it to be finitely axiomatizable.

Which direction `main` asserts: the answer the asker expects, namely that PA^top is NOT
finitely axiomatizable. A disproof of `main` would show that PA^top is finitely axiomatizable.

Modelling choices.

1. Language. `Ltop` is purely relational: two ternary relation symbols `add` and `mul`, the
   graphs of the partial operations, with equality built in (Mathlib's first-order logic) and
   no function or constant symbols. `AddRel x y z` reads x + y = z and `MulRel x y z` reads
   x * y = z. The order, zero, the largest number and the successor are defined from `add`:
   x ≤ y iff x + z = y for some z (`LeRel`); zero is the least element (`IsZeroElt`); the
   largest number is the greatest element (`IsTopElt`); `SuccRel x y` says that y is the least
   element strictly above x. Taking ≤ or a successor relation as extra primitive symbols
   together with these defining axioms is a definitional expansion, which does not change
   whether the theory is finitely axiomatizable.

2. Basic arithmetical axioms. The source does not list them. We take: ≤ is a linear order with
   a least element (zero) and a greatest element (the largest number), every element other
   than the largest one has an immediate successor, and the recursion equations
   x + 0 = x, x + S(y) = S(x + y), x * 0 = 0, x * S(y) = x * y + x, each written as a
   biconditional on the graphs, so that a sum or product is defined exactly when its value
   stays in range. All of these hold in every initial segment [0, N] of a model of
   I Delta_0 with the restricted graphs, which is how the source characterizes the models of
   PA^top; with full induction any reasonable choice of basic axioms gives the same models.
   Every finite structure {0, ..., N} with the truncated graphs of + and * is a model, for
   every N including N = 0.

3. Full induction: for every formula phi(x, p) of `Ltop` with finitely many parameters p and
   all values of the parameters, phi(0, p) and phi(x, p) → phi(S(x), p) for all x imply
   phi(x, p) for all x. It is stated semantically with Mathlib's `Formula.Realize`; each field
   of `IsPAtopModel` is the meaning of a first-order sentence or of the induction schema, so
   `IsPAtopModel` is exactly the class of models of a first-order `Ltop`-theory PA^top.

4. Finite axiomatizability: some finite set `T₀` of `Ltop`-sentences has exactly the models of
   PA^top (equivalently, by completeness, the same consequences). Structures are nonempty, as
   usual in first-order logic and in Mathlib's `Theory.ModelType`. Quantifying over
   `M : Type` suffices: `Ltop` is countable, so if `T₀` and PA^top had different models, a
   sentence true in all models of one would fail in some model of the other, and by downward
   Löwenheim-Skolem in a countable one.

Not stated here: the conditional second question, whether PA^top (if not finitely
axiomatizable) has a finitely axiomatizable extension in a language with new predicate
symbols but no new sorts that has arbitrarily large finite models. A finite axiomatization of
PA^top itself would be such an extension, since PA^top has a model of each finite size N + 1,
so a disproof of `main` also answers that question.
-/

namespace OMA.S_mo_327057

open FirstOrder FirstOrder.Language

/-- The relation symbols of PA^top: `add` and `mul`, both ternary. -/
inductive ArithRel : ℕ → Type
  | add : ArithRel 3
  | mul : ArithRel 3

/-- The purely relational language with the ternary relation symbols `add` and `mul`
(no function or constant symbols; equality is built into the logic). -/
def Ltop : Language := ⟨fun _ => Empty, ArithRel⟩

section Semantics

variable {M : Type*} [Ltop.Structure M]

/-- `AddRel x y z`: the symbol `add` holds of `(x, y, z)`, read x + y = z. -/
def AddRel (x y z : M) : Prop := Structure.RelMap (L := Ltop) ArithRel.add ![x, y, z]

/-- `MulRel x y z`: the symbol `mul` holds of `(x, y, z)`, read x * y = z. -/
def MulRel (x y z : M) : Prop := Structure.RelMap (L := Ltop) ArithRel.mul ![x, y, z]

/-- The order defined from addition: x ≤ y iff x + z = y for some z. -/
def LeRel (x y : M) : Prop := ∃ z, AddRel x z y

/-- `z` is zero, the least element. -/
def IsZeroElt (z : M) : Prop := ∀ x, LeRel z x

/-- `t` is the largest number. -/
def IsTopElt (t : M) : Prop := ∀ x, LeRel x t

/-- `SuccRel x y`: `y` is the immediate successor of `x`, the least element strictly above `x`. -/
def SuccRel (x y : M) : Prop := LeRel x y ∧ x ≠ y ∧ ∀ w, LeRel x w → x ≠ w → LeRel y w

end Semantics

/-- `M` is a model of PA^top: the basic arithmetical axioms for the partial operations
(a linear order with least element, immediate successors and the recursion equations for
`add` and `mul`), existence of the largest number, and induction for every `Ltop`-formula
with parameters. -/
structure IsPAtopModel (M : Type*) [Ltop.Structure M] : Prop where
  le_refl : ∀ x : M, LeRel x x
  le_antisymm : ∀ x y : M, LeRel x y → LeRel y x → x = y
  le_trans : ∀ x y z : M, LeRel x y → LeRel y z → LeRel x z
  le_total : ∀ x y : M, LeRel x y ∨ LeRel y x
  exists_zero : ∃ z : M, IsZeroElt z
  exists_top : ∃ t : M, IsTopElt t
  exists_succ : ∀ x : M, ¬ IsTopElt x → ∃ y, SuccRel x y
  add_zero : ∀ x z w : M, IsZeroElt z → (AddRel x z w ↔ w = x)
  add_succ : ∀ x y y' w : M, SuccRel y y' →
    (AddRel x y' w ↔ ∃ v, AddRel x y v ∧ SuccRel v w)
  mul_zero : ∀ x z w : M, IsZeroElt z → (MulRel x z w ↔ w = z)
  mul_succ : ∀ x y y' w : M, SuccRel y y' →
    (MulRel x y' w ↔ ∃ v, MulRel x y v ∧ AddRel v x w)
  induction : ∀ (k : ℕ) (φ : Ltop.Formula (Fin k ⊕ Unit)) (p : Fin k → M),
    (∀ z, IsZeroElt z → φ.Realize (Sum.elim p fun _ => z)) →
    (∀ x y, SuccRel x y → φ.Realize (Sum.elim p fun _ => x) →
      φ.Realize (Sum.elim p fun _ => y)) →
    ∀ x, φ.Realize (Sum.elim p fun _ => x)

/-- PA^top is not finitely axiomatizable: no finite set of `Ltop`-sentences has exactly the
models of PA^top. -/
theorem main :
    ¬ ∃ T₀ : Ltop.Theory, T₀.Finite ∧
      ∀ (M : Type) [Ltop.Structure M] [Nonempty M], M ⊨ T₀ ↔ IsPAtopModel M := by
  sorry

end OMA.S_mo_327057

import Mathlib

/-!
# Indiscernibles in the patterns of resemblance universe

Source: https://mathoverflow.net/questions/487352 (question by C7X, asked 2025-02-06, read in its
current form, revision 3 of 2025-08-30, together with its only answer).
Credit: @happyc0der

The source claim. Take Carlson's structure R_1 = (Ord, 0, +, ≤, ≤_1) from T. Carlson, Elementary
patterns of resemblance, Ann. Pure Appl. Logic 108 (2001). The language of first-order patterns has
a constant 0, relation symbols ≤ and ≤_1, and a symbol + that may be interpreted as a partial
function. For ordinals α and β, α ≤_1 β is defined by recursion on β: it holds iff the structure
(α, 0, +, ≤, ≤_1) is a Σ1-elementary substructure of (β, 0, +, ≤, ≤_1), where ≤_1 in each structure
is the part already defined below β. An infinite class I of ordinals is a class of Σ1-indiscernibles
for first-order patterns if for all increasing sequences α_0 < ... < α_n and β_0 < ... < β_n from I
of the same length and every Σ1 formula φ, R_1 satisfies φ(α_0, ..., α_n) iff it satisfies
φ(β_0, ..., β_n). Such a class is generating if the Skolem hull of I in R_1 is Ord. The questions:
(1) assuming GBC, does a class of Σ1-indiscernibles for first-order patterns exist? (2) what is the
least ordinal in any such class? (3) assuming GBC, is there a generating class of them?

Status in the source. The one answer (score 2, with one step only sketched) says yes to (1) and
(3). Its witness is the class of limit points of the class of all α with α <_1 β for every β > α.
It uses least-witness Skolem functions and Σ1 hulls. The asker welcomed it in a comment but has not
accepted it. For (2) it only guesses an ordinal written with Buchholz's collapsing functions,
without proof.

What main asserts: the affirmative answers to (1) and (3), as the answer claims. Since (3) implies
(1) the second conjunct alone is equivalent to main; both are written to follow the source. A
disproof of main shows that no generating class of Σ1-indiscernibles exists (in the Σ1-hull reading
below). Question (2) asks for a value and is not stated: the guessed value needs Buchholz's
functions, which Mathlib lacks.

Modelling choices.
* The language `Lpat` is relational: a unary symbol `zero` (x = 0), a ternary symbol `add`
  (x + y = z) and binary symbols `le` and `le1`. So + is read as the graph of ordinal addition. This
  is the convention of the literature: A. Freund, Patterns of resemblance and Bachmann-Howard fixed
  points (arXiv 2012.10292, Introduction) describes Carlson's enriched language as {0, +, ≤, ≤_1}
  with a constant 0 and + a ternary relation symbol interpreted as the graph of ordinal addition.
  The reading matters only in segments, where sums can leave the segment. If a quantifier-free
  formula could say that y + y is undefined, the sentence saying that some y + y is undefined would
  hold in the segment α + 1 and fail in α for every additively principal α. Also α ≤_1 α + 1 with
  α ≥ 1 forces α to be additively principal (otherwise a + c = α for some a, c < α, and the formula
  saying that a + c exists holds in α + 1 but not in α). So under that reading no α ≥ 1 would
  satisfy α ≤_1 α + 1, while Carlson's structure has ordinals α with α ≤_1 β for all β ≥ α (Freund,
  Introduction). In the full R_1 addition is total, and the graph and the partial-function readings
  define the same Σ1 relations.
* The constant 0 becomes the predicate x = 0. On nonempty segments the two readings are
  interchangeable (Σ1 formulas translate both ways), and the predicate lets the empty segment be a
  structure. Then 0 ≤_1 β holds only for β = 0 (the sentence that some x exists). With a constant
  the source leaves this case to convention; with either natural convention (only β = 0, or every
  β) the atomic formula le1(x, y) for x = 0 is quantifier-free definable from zero, so the choice
  changes neither ≤_1 on other pairs, nor which classes are Σ1-indiscernible, nor the Σ1 hulls.
* Σ1 formulas are Mathlib's `BoundedFormula.IsExistential`: a block of existential quantifiers in
  front of a quantifier-free formula (with equality, negation and all connectives). Freund,
  Section 2, states this convention for his generalisation of these patterns, in a language without
  function symbols. Formulas built from quantifier-free ones with conjunction, disjunction and
  existential quantifiers are equivalent to such prenex ones. Free variables are indexed by `Fin n`;
  there are no other parameters.
* The segment α is the subtype `Set.Iio α` with all four relations restricted
  (`patStr Subtype.val`), and R_1 is `patStr id leOne` on the type `Ordinal`. `Holds val R φ v` is
  truth of φ at v, and `R1Holds φ a` is truth in R_1.
* `Sigma1Elem R α β h` (for h : α ≤ β): every existential formula has the same truth value in the
  segment α and in the segment β at every assignment of its free variables in α, with le1 read as R
  in both. The direction from α to β is automatic, as α is a substructure of β.
* `leOne` is defined by well-founded recursion on β (`WellFounded.fix` for < on ordinals):
  leOne α β holds iff α ≤ β and the segment α is Σ1-elementary in the segment β, with le1 read as
  the already defined leOne γ δ for δ < β. Only such pairs occur in the two segments, so the else
  branch False is never used, and leOne α β is equivalent to the existence of h : α ≤ β with
  Sigma1Elem leOne α β h (checked in a scratch file).
* Classes of ordinals are sets `Set Ordinal.{u}`: all subsets of the ordinals of a universe, which
  is how classes look in a model of class theory whose sets are that universe. GBC is not modelled
  separately, and the statement is universe-polymorphic. Infinite means `Set.Infinite`, so an
  infinite set of ordinals also counts for (1), as in the source (revision 2 asked (1) for a set,
  assuming ZFC; revision 3 asks for an infinite class, assuming GBC).
* `IsSigma1Indisc I`: I is infinite, and for every n, every existential formula with free
  variables `Fin n`, and all strictly increasing a, b : Fin n → Ordinal with values in I, the
  formula holds of a in R_1 iff it holds of b.
* `sigma1Hull I` is the least class containing I that contains, for every existential formula
  φ(x_0, ..., x_(n-1), y) and every tuple a from the class such that some y satisfies φ(a, y) in
  R_1, the least such y (least-witness Skolem functions; `sInf` on ordinals). This is the Σ1 Skolem
  hull. The source says Skolem hull: revision 1 asked about full indiscernibles and the full
  first-order hull, and revision 2 restricted the indiscernibles and the embedding of the motivation
  to Σ1 but kept the words Skolem hull. The motivation (shifting the Σ1-indiscernibles of a
  generating class to get a Σ1-elementary embedding of R_1 into itself) and the answer both use Σ1
  hulls with least-witness Skolem functions. The full first-order least-witness hull contains the Σ1
  hull, so main also gives the affirmative answer under the full-hull reading; a disproof of main
  settles the Σ1 reading of (3) only.
* Witnessing only the last free variable loses nothing: relabelling free variables keeps a formula
  existential, and iterated least witnesses give witnesses for blocks of existential quantifiers.
-/

namespace OMA.S_mo_487352

open FirstOrder Language

universe u

/-- Relation symbols of the language of first-order patterns, by arity: `zero` (x = 0), `add`
(x + y = z, the graph of ordinal addition), `le` (≤) and `le1` (≤_1). -/
inductive PatRel : ℕ → Type
  | zero : PatRel 1
  | add : PatRel 3
  | le : PatRel 2
  | le1 : PatRel 2

/-- The language of first-order patterns as a relational first-order language: no function
symbols, relation symbols `PatRel`. -/
abbrev Lpat : Language := ⟨fun _ => Empty, PatRel⟩

/-- How the relation symbols are read on a type `T` of ordinals (given by `val : T → Ordinal`),
with `R` as the interpretation of ≤_1. -/
def patRel {T : Type (u + 1)} (val : T → Ordinal.{u}) (R : Ordinal.{u} → Ordinal.{u} → Prop) :
    ∀ {n : ℕ}, PatRel n → (Fin n → T) → Prop
  | _, .zero, x => val (x 0) = 0
  | _, .add, x => val (x 0) + val (x 1) = val (x 2)
  | _, .le, x => val (x 0) ≤ val (x 1)
  | _, .le1, x => R (val (x 0)) (val (x 1))

/-- The pattern structure (0, +, ≤, R) on a type `T` of ordinals, with + read as its graph. -/
abbrev patStr {T : Type (u + 1)} (val : T → Ordinal.{u}) (R : Ordinal.{u} → Ordinal.{u} → Prop) :
    Lpat.Structure T where
  funMap := fun e _ => Empty.elim e
  RelMap := fun r x => patRel val R r x

/-- Truth of the formula `φ` at the assignment `v` in the pattern structure `patStr val R`. -/
def Holds {T : Type (u + 1)} (val : T → Ordinal.{u}) (R : Ordinal.{u} → Ordinal.{u} → Prop)
    {n : ℕ} (φ : Lpat.Formula (Fin n)) (v : Fin n → T) : Prop :=
  @Formula.Realize Lpat T (patStr val R) (Fin n) φ v

/-- The segment α (the ordinals below α) is a Σ1-elementary substructure of the segment β, both
with ≤_1 read as `R`: every existential formula with free variables assigned in α has the same
truth value in both segments. -/
def Sigma1Elem (R : Ordinal.{u} → Ordinal.{u} → Prop) (α β : Ordinal.{u}) (h : α ≤ β) : Prop :=
  ∀ (n : ℕ) (φ : Lpat.Formula (Fin n)), φ.IsExistential →
    ∀ v : Fin n → Set.Iio α,
      (Holds Subtype.val R φ v ↔
        Holds Subtype.val R φ (Set.inclusion (Set.Iio_subset_Iio h) ∘ v))

/-- Carlson's relation α ≤_1 β, by well-founded recursion on β: α ≤ β and the segment α is
Σ1-elementary in the segment β, where ≤_1 is read as the relation already defined at every
δ < β (the only pairs occurring in the two segments). -/
noncomputable def leOne (α β : Ordinal.{u}) : Prop :=
  Ordinal.lt_wf.fix (C := fun _ => Ordinal.{u} → Prop)
    (fun β IH α => ∃ h : α ≤ β,
      Sigma1Elem (fun γ δ => if hδ : δ < β then IH δ hδ γ else False) α β h) β α

/-- Truth of a formula in R_1 = (Ord, 0, +, ≤, ≤_1) at an assignment of ordinals. -/
abbrev R1Holds {n : ℕ} (φ : Lpat.Formula (Fin n)) (a : Fin n → Ordinal.{u}) : Prop :=
  Holds id leOne φ a

/-- `I` is an infinite class of Σ1-indiscernibles for first-order patterns: all strictly
increasing tuples of the same length from `I` satisfy the same existential formulas in R_1. -/
def IsSigma1Indisc (I : Set Ordinal.{u}) : Prop :=
  I.Infinite ∧
    ∀ (n : ℕ) (φ : Lpat.Formula (Fin n)), φ.IsExistential →
      ∀ a b : Fin n → Ordinal.{u}, StrictMono a → StrictMono b →
        (∀ i, a i ∈ I) → (∀ i, b i ∈ I) →
          (R1Holds φ a ↔ R1Holds φ b)

/-- The Σ1 Skolem hull of `I` in R_1 with least-witness Skolem functions: the least class
containing `I` and, for every existential formula φ(x, y) and every tuple x from the class such
that φ(x, y) holds in R_1 for some y, the least such y. -/
def sigma1Hull (I : Set Ordinal.{u}) : Set Ordinal.{u} :=
  ⋂₀ {H | I ⊆ H ∧
    ∀ (n : ℕ) (φ : Lpat.Formula (Fin (n + 1))), φ.IsExistential →
      ∀ a : Fin n → Ordinal.{u}, (∀ i, a i ∈ H) →
        ∀ x, R1Holds φ (Fin.snoc a x) →
          sInf {y | R1Holds φ (Fin.snoc a y)} ∈ H}

/-- Questions (1) and (3) with the answers the only answer gives: a class of Σ1-indiscernibles
for first-order patterns exists, and there is one whose Σ1 Skolem hull in R_1 is all of Ord. -/
theorem main :
    (∃ I : Set Ordinal.{u}, IsSigma1Indisc I) ∧
      (∃ I : Set Ordinal.{u}, IsSigma1Indisc I ∧ sigma1Hull I = Set.univ) := by
  sorry

end OMA.S_mo_487352

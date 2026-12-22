import Mathlib

/-!
# Has there been any progress on this open problem about co-well-poweredness of accessible categories?

Source: https://mathoverflow.net/questions/455750/has-there-been-any-progress-on-this-open-problem-about-co-well-poweredness-of-ac
Credit: @happyc0der

The question (MathOverflow 455750), closely paraphrased: assuming a proper class of strongly
compact cardinals, every accessible category is co-well-powered (Makkai and Paré, Proposition
6.2.2 and Theorem 6.3.8); conversely, every accessible category being co-well-powered implies a
proper class of measurable cardinals (Adámek and Rosický, Example A.19). In the words of the
asker (quotation marks dropped, spelling normalized): Thus the large cardinal strength of the
assertion every accessible category is co-well-powered lies somewhere between there is a proper
class of strongly compacts and there is a proper class of measurables, but as far as I know this
is an open problem. Has there been any development on this open problem?

The only answer (MO answer 519875) reports: The recent preprint The large cardinal strength of
co-well-poweredness in accessible categories by Fernandes and Duzi establishes that every
accessible category is co-well-powered if and only if there is a proper class of almost strongly
compact cardinals.

G. Fernandes and M. Duzi, arXiv:2612.29340 (17 Dec 2026), Theorem 1.6: In ZFC, every accessible
category is co-well-powered if and only if there is a proper class of almost strongly compact
cardinals. Their Definition 2.1: A filter is δ-complete if it is closed under intersections of
fewer than δ members. For uncountable cardinals δ ≤ τ, τ is δ-strongly compact if, for every set
X and every proper τ-complete filter F on X, there is a δ-complete ultrafilter U on X with
F ⊆ U. An uncountable cardinal τ is almost strongly compact if it is δ-strongly compact for each
uncountable δ < τ. We allow singular τ.
The paper presents Theorem 1.6 as the solution of Problem 11(b) of Adámek and Rosický (1994). It
proves the only-if direction itself and takes the if direction from K. Hirata, Sixteen problems
on locally presentable and accessible categories (preprint, 2026), Corollary XI.3.3. Both
sources are 2026 preprints.

`main` states this equivalence (the characterization reported by the answer), with the
categorical assertion on the left. A disproof of `main` would show that the reported
characterization fails.

## Modelling choices

* Sets and classes. Sets are types in `Type u` and cardinals are `Cardinal.{u}`. A category is a
  type of objects `C : Type (u+1)` (a class) with hom-sets in `Type u` (`Category.{u} C`, so it is
  locally small). Every accessible category with small hom-sets is equivalent to one of this form
  (each object is a small colimit of objects from a small set of generators), and
  co-well-poweredness is invariant under equivalence (`wellPowered_congr`), so no accessible
  category is missed. The objects must not live in `Type u`: every small category is
  co-well-powered (`wellPowered_of_smallCategory`), which would make the left side trivially true.
* Accessible is Mathlib's `IsAccessibleCategory.{u} C`: there is a regular cardinal
  `κ : Cardinal.{u}` (regular cardinals are infinite in Mathlib) such that `C` has colimits of all
  `κ`-filtered diagrams indexed by small categories (`J : Type u`), and an essentially small class
  of `κ`-presentable objects (objects whose hom-functor preserves these colimits) such that every
  object is a colimit of a small `κ`-filtered diagram of such objects. This is the definition of
  Adámek and Rosický and of Makkai and Paré (Definition 1.5 of the paper). The paper uses
  `κ`-directed posets in place of `κ`-filtered categories, which gives the same notion: every
  small `κ`-filtered category admits a final functor from a `κ`-directed poset (Deligne, SGA 4 I
  8.1.6; Adámek and Rosický, Theorem 1.5 and Remark 1.21; in Mathlib
  `IsCardinalFiltered.exists_cardinal_directed`). The universe annotation `.{u}` matters: it puts
  `κ` in `Cardinal.{u}` and makes the indexing categories small.
* Co-well-powered is `WellPowered.{u} Cᵒᵖ`, the Mathlib convention for well-copowered categories
  (used for example in `hasTerminal_of_isSeparating`). For an object `X`, the type
  `Subobject (Opposite.op X)` consists of the monomorphisms into `op X` in `Cᵒᵖ` up to isomorphism
  over `op X`, that is, of the epimorphisms out of `X` in `C` up to isomorphism under `X`: the
  quotients of `X` of Definition 1.1 of the paper. `WellPowered.{u}` asks that this type be
  `u`-small for every `X`, which is the same as having a set of representatives of the quotients
  of `X`.
* A filter `F` on `X : Type u` is `δ`-complete iff `CardinalInterFilter F δ` (the intersection of
  any set of fewer than `δ` members is a member; sets and families of fewer than `δ` members give
  the same condition). Proper means `F.NeBot` (the empty set is not a member). Ultrafilters are
  Mathlib ultrafilters `Ultrafilter X`, and `F ⊆ U` is written `∀ s ∈ F, s ∈ U` (in the order of
  Mathlib on filters this is `↑U ≤ F`).
* Uncountable means `ℵ₀ < τ`. No regularity is assumed of `τ`, so singular `τ` are allowed. The
  side condition `δ ≤ τ` in the definition of `δ`-strongly compact is not repeated, because the
  notion is only used with `δ < τ`.
* A proper class of cardinals is an unbounded one: for every cardinal `α` there is an almost
  strongly compact `τ > α`. By the letter of Definition 2.1, `ℵ₁` is (vacuously) almost strongly
  compact, since there is no uncountable `δ < ℵ₁`; one cardinal does not affect unboundedness.
* In ZFC the left side ranges over class-sized categories; the paper explains that it can be
  written as one first-order sentence by quantifying over set-coded basic theories. Here it is a
  quantification over all `C : Type (u+1)`, for each universe `u`.
-/

namespace OMA.S_mo_455750

universe u

open CategoryTheory Cardinal

/-- `IsDeltaStronglyCompact δ τ` says that the cardinal `τ` is `δ`-strongly compact
(Fernandes and Duzi, Definition 2.1): for every set `X` and every proper (`F.NeBot`)
`τ`-complete filter `F` on `X`, there is a `δ`-complete ultrafilter `U` on `X` with `F ⊆ U`.
A filter is `c`-complete when it is closed under intersections of fewer than `c` members,
which is `CardinalInterFilter F c`. -/
def IsDeltaStronglyCompact (δ τ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u) (F : Filter X), F.NeBot → CardinalInterFilter F τ →
    ∃ U : Ultrafilter X, CardinalInterFilter (U : Filter X) δ ∧ ∀ s ∈ F, s ∈ U

/-- An uncountable cardinal `τ`, possibly singular, is almost strongly compact if it is
`δ`-strongly compact for each uncountable cardinal `δ < τ` (Fernandes and Duzi,
Definition 2.1). -/
def IsAlmostStronglyCompact (τ : Cardinal.{u}) : Prop :=
  ℵ₀ < τ ∧ ∀ δ : Cardinal.{u}, ℵ₀ < δ → δ < τ → IsDeltaStronglyCompact δ τ

/-- Fernandes and Duzi, arXiv:2612.29340, Theorem 1.6, as reported in the answer to MO 455750:
every accessible category (objects in `Type (u+1)`, hom-sets in `Type u`) is co-well-powered
if and only if there is a proper class of almost strongly compact cardinals, that is, they are
unbounded in `Cardinal.{u}`. -/
theorem main :
    (∀ (C : Type (u+1)) [Category.{u} C], IsAccessibleCategory.{u} C → WellPowered.{u} Cᵒᵖ) ↔
      ∀ α : Cardinal.{u}, ∃ τ : Cardinal.{u}, α < τ ∧ IsAlmostStronglyCompact τ := by
  sorry

end OMA.S_mo_455750

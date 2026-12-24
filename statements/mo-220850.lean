import Mathlib

/-!
# Where do uncountable models collapse to?

Source: https://mathoverflow.net/questions/220850
Credit: @happyc0der

The source (Noah Schweber) fixes a complete first-order theory T in a finite, or at worst
countable, language, and defines:

> Given any model M ⊨ T of cardinality κ, we can ask whether M can be made isomorphic to
> any countable model N ⊨ T in the ground model; that is, whether there is some N ⊨ T,
> which is countable, such that V[G] ⊨ M ≅ N for G Col(κ,ω)-generic over V. For
> simplicity, we'll say M collapses to N.

and asks:

> Is there a theory T with countably many countable models, including M_0 ≺ M_1, such that
> M_0 can be collapsed to by some uncountable structure but M_1 cannot?
> That is, can there be gaps in the range of the collapse?

Below, `N` is the (uncountable) model that collapses, and `M₀`, `M₁` are the countable
models of the question.

Modelling choices.
- Collapsing. Forcing is not available in Mathlib, so `N collapses to M` (for countable `M`)
  is replaced by `PotIso L N M`: Karp's back-and-forth equivalence `N ≡_{∞ω} M`, i.e. there
  is a nonempty family `I` of isomorphisms between finitely generated substructures of `N`
  and `M` (Mathlib's `FGEquiv`) such that every member of `I` extends, inside `I`, to one
  whose domain contains any prescribed element of `N`, and to one whose codomain contains
  any prescribed element of `M`. For countable `M` and arbitrary `N` this is equivalent, in
  ZFC, to the source's notion (the Barwise-Karp fact that the asker recalls). A
  back-and-forth system in V is still one in V[G], where `N` and `M` are both countable, so
  the usual back-and-forth argument produces an isomorphism there; conversely, if a
  condition p forces that a name f is an isomorphism, then the finite partial maps that
  some q ≤ p forces to be contained in f form a back-and-forth system in V. Using
  isomorphisms between finitely generated substructures instead of finite partial maps
  that preserve atomic formulas changes nothing: restrict to finite generating sets, or
  extend to the generated substructures. This notion also agrees with the reformulation
  in the source via extendible models (Paul Larson's comment and the asker's edit).
- Countable language: `Countable L.Symbols` (finite languages included).
- Complete theory: Mathlib's `Theory.IsComplete` (satisfiable, and every sentence or its
  negation is a consequence).
- Countably many countable models: at most ℵ₀ isomorphism classes of countable models of
  `T` (finitely many allowed), as in the usage around Vaught's conjecture: a sequence of
  models such that every countable model is isomorphic to one of its members.
- `M₀ ≺ M₁`: an elementary embedding `M₀ ↪ₑ[L] M₁`; for an existence claim this is the
  same as an elementary substructure. Since `M₀` is collapsed to and `M₁` is not, the two
  are non-isomorphic, so a strict or a non-strict reading of ≺ gives the same question.
- Uncountable structure: an uncountable model of `T`. Nothing is lost by requiring a model
  of `T`: a structure that is `≡_{∞ω}` to a model of `T` is elementarily equivalent to it.
- Universes: the language and all models live in `Type`. Nothing is lost: if some
  uncountable structure of any size is `≡_{∞ω}` to a countable `M`, it satisfies the Scott
  sentence of `M`, and downward Löwenheim-Skolem for a countable fragment of `L_{ω₁ω}`
  gives such a structure of size ℵ₁.
- Direction: the source has no posted answer. `main` asserts the positive answer (gaps can
  occur), in line with a later comment by Paul Larson that his version of the question,
  which he asked Shelah, has a relatively easy positive answer. A proof of `¬ main`
  answers no.
-/

namespace OMA.S_mo_220850

open FirstOrder FirstOrder.Language

universe u v w w'

/-- Potential isomorphism (Karp's `M ≡_{∞ω} N`): a nonempty family of isomorphisms between
finitely generated substructures of `M` and `N` with the back-and-forth property. -/
def PotIso (L : FirstOrder.Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∃ I : Set (L.FGEquiv M N), I.Nonempty ∧
    (∀ f ∈ I, ∀ m : M, ∃ g ∈ I, f.1 ≤ g.1 ∧ m ∈ g.1.dom) ∧
    (∀ f ∈ I, ∀ n : N, ∃ g ∈ I, f.1 ≤ g.1 ∧ n ∈ g.1.cod)

/-- `T` has at most countably many countable models up to isomorphism. -/
def CountablyManyCountableModels {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Prop :=
  ∃ F : ℕ → T.ModelType.{0, 0, 0}, ∀ M : T.ModelType.{0, 0, 0}, Countable M →
    ∃ i, Nonempty (M ≃[L] F i)

/-- There is a complete theory `T` in a countable language with at most countably many
countable models, and countable models `M₀ ≼ M₁` of `T`, such that some uncountable model
of `T` collapses to `M₀` but no uncountable model of `T` collapses to `M₁`. -/
theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (T : L.Theory),
      Countable L.Symbols ∧ T.IsComplete ∧ CountablyManyCountableModels T ∧
      ∃ M₀ M₁ : T.ModelType.{0, 0, 0},
        Countable M₀ ∧ Countable M₁ ∧ Nonempty (M₀ ↪ₑ[L] M₁) ∧
        (∃ N : T.ModelType.{0, 0, 0}, Uncountable N ∧ PotIso L N M₀) ∧
        (∀ N : T.ModelType.{0, 0, 0}, Uncountable N → ¬ PotIso L N M₁) := by
  sorry

end OMA.S_mo_220850

import Mathlib

/-!
# Groups with an indexed word problem: only the virtually free ones?

Source: https://arxiv.org/abs/2609.13871 (Takao Yuyama, On the Kanazawa–Salvati Conjecture,
arXiv 2026), Sections 1.1.2, 2.4 and 5.1, where the question is recorded as open.
Credit: @happyc0der

## The question

The problem page: If the set of words that represent 1 in a finitely generated group is an
indexed language, must the group contain a free subgroup of finite index? What is known: true
for context-free languages (Muller and Schupp); no other group with indexed word problem is
known (R. Gilman; M. Elder, 2005).

The source, Section 5.1: Combining Muller and Schupp's theorem with Dunwoody's accessibility
theorem shows that the word problem of a finitely generated group G is context-free if and only
if G is virtually free, that is, G has a free subgroup of finite index. [...] The classification
of groups with indexed word problems remains open. [...] Gilman later remarked that it did not
seem to be known whether the word problem of Z × Z is indexed. [...] Elder explicitly conjectured
a negative answer [...]. To our knowledge, no finitely generated group that is not virtually free
is known to have an indexed word problem.

Conventions of the source. Section 1.1.2: a choice of generators for a finitely generated group
G is a surjective monoid homomorphism π : Σ* → G, where Σ is a finite alphabet; the word problem
of G with respect to π is the language π⁻¹(1_G). Section 2.4: whether the word problem belongs
to a class of languages closed under inverse homomorphisms does not depend on the choice of
generators, and the class IL of indexed languages (Aho 1968) is closed under rational
transductions, in particular under inverse homomorphisms.

## What `main` states

For every group `G`, every finite alphabet `X` and every map `π : X → G` whose extension
`w ↦ (w.map π).prod` to words is surjective (a choice of generators in the sense of the source):
if the word problem `wordProblem π = π⁻¹(1)` is an indexed language, then `G` has a subgroup of
finite index that is a free group. This is the answer yes, the expected one: no counterexample
is known, and the conjecture of Elder that the word problem of Z × Z is not indexed is a special
case. A disproof of `main` is a finitely generated group that is not virtually free together with
a choice of generators for which the word problem is indexed; it answers no.

## Indexed grammars

The source uses the class IL of Aho (1968) without restating its definition. We use the normal
form of Hopcroft and Ullman (1979, Section 14.3), which generates the same class. An indexed
grammar is G = (N, T, F, P, S) with nonterminals N, terminals T, indices F, start symbol S and a
finite set P of productions of three forms, where A, B ∈ N, f ∈ F and α ∈ (N ∪ T)* (possibly
empty), and α[σ] denotes α with the stack σ ∈ F* attached to every nonterminal:
1. A[σ] → α[σ] (copy),
2. A[σ] → B[fσ] (push),
3. A[fσ] → α[σ] (pop).
A sentential form is a string over T and N[F*]. One derivation step rewrites one nonterminal
anywhere in the string: β A[φ] γ ⇒ β α[φ] γ for a production of type 1, β A[φ] γ ⇒ β B[fφ] γ for
type 2, and β A[fφ] γ ⇒ β α[φ] γ for type 3. The language is L(G) = { w ∈ T* | S[] ⇒* w }, where
⇒* is the reflexive transitive closure of ⇒.

Same class as Aho's original definition: a production A → X_1η_1 ⋯ X_kη_k of Aho (η_i ∈ F*) is
simulated by a copy production A → Y_1 ⋯ Y_k followed by chains of push productions on fresh
nonterminals Y_i, and an index production A → α of a flag f is exactly the pop production
A[fσ] → α[σ]; conversely, each of the three forms above is an instance of Aho's productions or
index productions.

## Modelling choices

* Choice of generators: an arbitrary finite type `X` (the alphabet Σ) and a map `π : X → G`
  giving the images of the letters; the monoid homomorphism Σ* → G of the source is
  `w ↦ (w.map π).prod`, and its surjectivity is the first hypothesis of `main`. Such a choice
  exists exactly when `G` is finitely generated, so no separate finite generation hypothesis is
  needed. `main` quantifies over all choices of generators; by Section 2.4 of the source this is
  equivalent to asking it for one choice, and the usual alphabet of generators and their
  inverses is a special case.
* `G : Type`. A finitely generated group is a quotient of the free group on a finite type in
  `Type`, and both the hypotheses and the conclusion are invariant under isomorphism, so this
  loses nothing.
* Virtually free is `∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H`. Mathlib's `IsFreeGroup`
  includes the trivial group (free on the empty type), so finite groups count as virtually free,
  as in the theorem of Muller and Schupp.
* The terminal alphabet of the grammars is `X` itself. This loses nothing: no production rewrites
  a terminal, so a derivation that produces a terminal outside `X` cannot end in a word over `X`,
  and deleting the productions that contain such terminals does not change the language.
* Nonterminals `N` and indices `F` are arbitrary finite types (binders of `IsIndexed`) and the
  finite set `P` is a list `rules` (repetitions are harmless). Finiteness of `N` and `F` does not
  affect the class of languages anyway, since only the start symbol and the symbols occurring in
  the finitely many productions can occur in a derivation.
* Right-hand sides α are lists of Mathlib's `Symbol T N`. A sentential form is a list of
  `Symbol T (N × List F)`: terminals, and nonterminals carrying their stacks, the head of the list
  being the top (leftmost) index. The start form is `S[]`, and a word `w ∈ T*` is the sentential
  form `w.map Symbol.terminal`, as in Mathlib's `ContextFreeGrammar.language`.
* Exactly the three forms of productions are allowed. Productions with empty right-hand side are
  allowed, as in Aho and in Hopcroft and Ullman; this matters here, since every word problem
  contains the empty word. As in both definitions, no production tests for an empty stack.
-/

namespace OMA.S_indexed_word_problem_virtually_free

/-- A production of an indexed grammar in the normal form of Hopcroft and Ullman (1979,
Section 14.3), with terminals `T`, nonterminals `N` and indices `F`. A right-hand side
`α ∈ (N ∪ T)*` is a list of Mathlib's `Symbol T N` and may be empty. -/
inductive Rule (T N F : Type) where
  /-- Type 1, `A[σ] → α[σ]`: the stack of `A` is copied to every nonterminal of `α`. -/
  | copy (A : N) (α : List (Symbol T N))
  /-- Type 2, `A[σ] → B[fσ]`: the index `f` is pushed onto the stack. -/
  | push (A B : N) (f : F)
  /-- Type 3, `A[fσ] → α[σ]`: the top index `f` is popped and the rest of the stack is copied to
  every nonterminal of `α`. -/
  | pop (A : N) (f : F) (α : List (Symbol T N))

/-- An indexed grammar with terminals `T`, nonterminals `N` and indices `F`: a start symbol and a
finite list of productions. Finiteness of `N` and `F` is imposed in `IsIndexed`. -/
structure IndexedGrammar (T N F : Type) where
  /-- The start symbol `S`. -/
  start : N
  /-- The productions. -/
  rules : List (Rule T N F)

namespace IndexedGrammar

variable {T N F : Type}

/-- `attach σ α` is `α[σ]`: the stack `σ` is attached to every nonterminal of `α`, and terminals
stay terminals. Symbols of sentential forms are `Symbol T (N × List F)`: terminals, and
nonterminals with their stacks, the head of a stack being its top (leftmost) index. -/
def attach (σ : List F) (α : List (Symbol T N)) : List (Symbol T (N × List F)) :=
  α.map fun
    | .terminal a => .terminal a
    | .nonterminal B => .nonterminal (B, σ)

/-- `G.Rewrites x ρ`: a production of `G` rewrites the nonterminal with stack `x = A[φ]` into the
string `ρ`. -/
inductive Rewrites (G : IndexedGrammar T N F) : N × List F → List (Symbol T (N × List F)) → Prop
  /-- A production `A[σ] → α[σ]` rewrites `A[φ]` into `α[φ]`. -/
  | copy {A : N} {α : List (Symbol T N)} (φ : List F) (h : Rule.copy A α ∈ G.rules) :
      Rewrites G (A, φ) (attach φ α)
  /-- A production `A[σ] → B[fσ]` rewrites `A[φ]` into `B[fφ]`. -/
  | push {A B : N} {f : F} (φ : List F) (h : Rule.push A B f ∈ G.rules) :
      Rewrites G (A, φ) [.nonterminal (B, f :: φ)]
  /-- A production `A[fσ] → α[σ]` rewrites `A[fφ]` into `α[φ]`. -/
  | pop {A : N} {f : F} {α : List (Symbol T N)} (φ : List F) (h : Rule.pop A f α ∈ G.rules) :
      Rewrites G (A, f :: φ) (attach φ α)

/-- One derivation step `β A[φ] γ ⇒ β ρ γ`, where a production of `G` rewrites `A[φ]` into `ρ`
and `β`, `γ` are arbitrary sentential forms. -/
def Produces (G : IndexedGrammar T N F) (u v : List (Symbol T (N × List F))) : Prop :=
  ∃ (β γ : List (Symbol T (N × List F))) (x : N × List F) (ρ : List (Symbol T (N × List F))),
    G.Rewrites x ρ ∧ u = β ++ .nonterminal x :: γ ∧ v = β ++ ρ ++ γ

/-- The language `L(G) = { w ∈ T* | S[] ⇒* w }`: the words derivable in finitely many steps from
the start symbol with the empty stack. -/
def language (G : IndexedGrammar T N F) : Language T :=
  {w | Relation.ReflTransGen G.Produces [.nonterminal (G.start, [])] (w.map .terminal)}

end IndexedGrammar

/-- A language over `T` is indexed if it is the language of an indexed grammar with terminals
`T` and finitely many nonterminals and indices. -/
def IsIndexed {T : Type} (L : Language T) : Prop :=
  ∃ (N F : Type) (_ : Finite N) (_ : Finite F) (G : IndexedGrammar T N F), G.language = L

/-- The word problem `π⁻¹(1)` of a group `G` with respect to the letters `π : X → G`: the words
over `X` whose product in `G` is `1`. -/
def wordProblem {X G : Type} [Group G] (π : X → G) : Language X :=
  {w | (w.map π).prod = 1}

/-- A finitely generated group whose word problem, for some choice of generators, is an indexed
language has a free subgroup of finite index (the answer yes to the question of the source). -/
theorem main : ∀ (G : Type) [Group G] (X : Type) [Finite X] (π : X → G),
    Function.Surjective (fun w : List X => (w.map π).prod) →
    IsIndexed (wordProblem π) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  sorry

end OMA.S_indexed_word_problem_virtually_free

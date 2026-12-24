import Mathlib

/-!
# Is equivalence of unambiguous context-free grammars decidable?

Source: https://link.springer.com/chapter/10.1007/978-3-032-01475-7_10
(V. Makarov, Checking whether Two Unambiguous Context-Free Grammars Describe the Same Set of
Strings of Length n, DLT 2025, LNCS, pages 138-152). The same slice result is in Makarov's arXiv
preprint 2212.03861 (Cocke-Younger-Kasami-Schwartz-Zippel algorithm and relatives). The Left to
Solve page unambiguous-cfg-equivalence also cites L. Clemente, arXiv 2006.05275 (On the
complexity of the universality and inclusion problems for unambiguous context-free grammars), and
the TCS500 entry of provetogether.org.
Credit: @happyc0der

## The question

Problem 1 of arXiv 2212.03861 (The equivalence problem for unambiguous grammars): You are given
two ordinary grammars G1 and G2. Moreover, you know that they are both unambiguous from a 100%
trustworthy source. Is there an algorithm to tell whether L(G1) and L(G2) are equal? Because the
grammars are guaranteed to be unambiguous, the algorithm may behave arbitrarily if either of G1
and G2 is ambiguous, including not terminating at all.

Ordinary grammars are context-free grammars. Clemente (Section 5) remarks that decidability of
the equivalence problem UCFG = UCFG is not known; in his Section 3 a context-free grammar is
unambiguous if every accepted word has exactly one derivation tree. The Left to Solve page asks:
given two context-free grammars that are promised to be unambiguous (every word they generate has
exactly one parse tree, equivalently one leftmost derivation), is there an algorithm that decides
whether they generate the same language? The algorithm may answer anything on inputs that break
the promise. An answer is a Lean proof that a computable decider exists for the promise problem,
or that none exists. The TCS500 version asks, for two grammars over the same finite terminal
alphabet, each promised to be unambiguous (every generated word has at most one parse tree), for
a deterministic algorithm that always terminates and decides whether the languages are equal.

Status, as reported by the page and the cited papers: open. Equivalence is undecidable for
general context-free grammars and decidable for deterministic ones (Senizergues 1997/2001), while
inclusion is undecidable even for deterministic ones. Universality of unambiguous grammars is
decidable (in PSPACE by Clemente), as is equivalence of an unambiguous grammar with a regular
language; the slice version (the words of one given length n) is in randomized polynomial time
(Makarov, DLT 2025). Makarov sees heuristic evidence that equivalence for unambiguous grammars is
much weaker than for arbitrary grammars, which can encode computation histories of Turing machines.

## What `main` states

There is a computable function `f` on pairs of explicitly given grammars, with values in `Bool`,
such that for every pair `g₁ g₂` of unambiguous grammars, `f (g₁, g₂) = true` exactly when the two
languages are equal. This is the answer yes (equivalence of unambiguous grammars is decidable). A
disproof of `main`, i.e. a proof of its negation, answers no.

## Modelling choices

* Grammars and languages are Mathlib's `ContextFreeGrammar ℕ` and `ContextFreeGrammar.language`.
  A Mathlib grammar carries a type of nonterminals, so it cannot be the input of an algorithm;
  the input is an explicit finite description `EncCFG`, a list of rules `(A, rhs)` in which
  `Sum.inl B` stands for the nonterminal `B` and `Sum.inr a` for the terminal `a`. `toCFG`
  decodes it into the Mathlib grammar with nonterminals `ℕ`, initial nonterminal `0`, and rule
  set the finite set of the listed rules (a rule listed twice is one rule). Every context-free
  grammar over a finite alphabet of natural numbers arises this way up to renaming nonterminals,
  and fixing the initial nonterminal to `0` loses nothing.
* Terminals are natural numbers. A grammar mentions finitely many of them, so it is a grammar over
  a finite alphabet, and whether two languages are equal does not depend on the ambient alphabet.
  One algorithm has to work for all finite alphabets at once. This is no strengthening: coding the
  letters by binary blocks of one fixed length turns grammars into grammars over two letters,
  keeps unambiguity in both directions (parse trees correspond one to one) and keeps equality and
  inequality of languages (the block code is injective on words), so a decider for two letters
  yields one for all alphabets.
* Unambiguity (`IsUnambiguous`): every terminal word has at most one leftmost derivation from the
  initial nonterminal. A leftmost derivation is recorded as the list of rules applied, in order,
  each to the leftmost nonterminal of the current string; `LeftmostRewrites` is Mathlib's
  `ContextFreeRule.Rewrites` with only terminals allowed before the rewritten nonterminal. The
  leftmost derivations of a word correspond one to one to its parse trees (derivation trees), so
  this is the usual notion: every generated word has exactly one parse tree. Rules are compared as
  values, as in a parse tree, whose nodes record a nonterminal and its children but no rule index.
  A Lean proof kept outside this file shows that a terminal word has a leftmost derivation from a
  string exactly when Mathlib's `Derives` reaches it; hence `IsUnambiguous g` holds exactly when
  every word of `g.language` has exactly one leftmost derivation.
* An algorithm is a total function that is `Computable` in Mathlib's sense, for the standard
  `Primcodable` encoding of `EncCFG × EncCFG`; its values on pairs that break the promise are
  unconstrained. The arXiv version also allows the algorithm to run forever on such pairs. This
  gives the same question, because ambiguity is semi-decidable (search for a word with two
  different leftmost derivations): run such a possibly nonterminating decider and this search in
  parallel, and answer as soon as one of them stops.
-/

namespace OMA.S_unambiguous_cfg_equivalence

/-- One leftmost rewriting step by the rule `r`. This is Mathlib's `ContextFreeRule.Rewrites`
(constructors `head` and `cons`), except that the symbols passed over before the rewritten
occurrence of `r.input` must be terminals: `r` is applied to the leftmost nonterminal of the
string, which has to be `r.input`. -/
inductive LeftmostRewrites {T N : Type*} (r : ContextFreeRule T N) :
    List (Symbol T N) → List (Symbol T N) → Prop
  | head (s : List (Symbol T N)) :
      LeftmostRewrites r (Symbol.nonterminal r.input :: s) (r.output ++ s)
  | cons (t : T) {s₁ s₂ : List (Symbol T N)} (hrs : LeftmostRewrites r s₁ s₂) :
      LeftmostRewrites r (Symbol.terminal t :: s₁) (Symbol.terminal t :: s₂)

/-- `LeftmostDerivation g rs u v`: applying the rules of `g` listed in `rs`, in this order, each
one to the leftmost nonterminal of the current string, turns `u` into `v`. -/
def LeftmostDerivation {T : Type*} (g : ContextFreeGrammar T) :
    List (ContextFreeRule T g.NT) → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | [], u, v => u = v
  | r :: rs, u, v => r ∈ g.rules ∧ ∃ m, LeftmostRewrites r u m ∧ LeftmostDerivation g rs m v

/-- A context-free grammar is unambiguous when every terminal word has at most one leftmost
derivation from the initial nonterminal (equivalently, at most one parse tree). -/
def IsUnambiguous {T : Type*} (g : ContextFreeGrammar T) : Prop :=
  ∀ (w : List T) (rs rs' : List (ContextFreeRule T g.NT)),
    LeftmostDerivation g rs [Symbol.nonterminal g.initial] (w.map Symbol.terminal) →
    LeftmostDerivation g rs' [Symbol.nonterminal g.initial] (w.map Symbol.terminal) →
    rs = rs'

/-- An explicitly given context-free grammar: a list of rules `(A, rhs)` with nonterminals and
terminals in `ℕ`; in `rhs`, `Sum.inl B` stands for the nonterminal `B` and `Sum.inr a` for the
terminal `a`. The initial nonterminal is `0`. -/
abbrev EncCFG := List (ℕ × List (ℕ ⊕ ℕ))

/-- The Mathlib rule `A → rhs` described by the pair `(A, rhs)`. -/
def toRule (r : ℕ × List (ℕ ⊕ ℕ)) : ContextFreeRule ℕ ℕ :=
  ⟨r.1, r.2.map (Sum.elim Symbol.nonterminal Symbol.terminal)⟩

/-- The Mathlib context-free grammar described by `g`: terminals and nonterminals in `ℕ`, initial
nonterminal `0`, and the listed rules. -/
abbrev toCFG (g : EncCFG) : ContextFreeGrammar ℕ where
  NT := ℕ
  initial := 0
  rules := (g.map toRule).toFinset

/-- Equivalence of unambiguous context-free grammars is decidable: some computable `Bool`-valued
function on pairs of explicitly given grammars answers correctly, on every pair of unambiguous
grammars, whether their languages are equal (its values on other pairs are unconstrained). -/
theorem main :
    ∃ f : EncCFG × EncCFG → Bool, Computable f ∧
      ∀ g₁ g₂ : EncCFG, IsUnambiguous (toCFG g₁) → IsUnambiguous (toCFG g₂) →
        (f (g₁, g₂) = true ↔ (toCFG g₁).language = (toCFG g₂).language) := by
  sorry

end OMA.S_unambiguous_cfg_equivalence

import Mathlib

/-!
# Are nondeterministic two-way two-head automata more powerful than deterministic ones?

Source: https://arxiv.org/abs/0906.3051
(M. Holzer, M. Kutrib, A. Malcher, Multi-Head Finite Automata: Characterizations, Concepts and
Open Problems, EPTCS 1 (2009) 93-107, Section 2); see also the survey by the same authors,
Complexity of multi-head finite automata: Origins and directions, Theoret. Comput. Sci. 412
(2011) 83-96, https://doi.org/10.1016/j.tcs.2010.08.024.
Credit: @happyc0der

## The question

As posed on the problem page: a two-way two-head finite automaton reads ⊢w⊣ with two read-only
heads that move left, right or stay; each step depends on the state and the two symbols under the
heads (the heads cannot tell whether they coincide). The automaton accepts w if some computation
from the start state with both heads on ⊢ reaches an accepting state. Is there a language over
some finite alphabet accepted by a nondeterministic such automaton but by no deterministic one?

Written with the classes of the source, this asks whether the inclusion of L(2DFA(2)) in
L(2NFA(2)) is strict. The source, right after its Theorem 5: Whether nondeterminism is better than
determinism in the two-way setting, is an open problem. In fact, in [44] it was shown that the
equality for at least one k ≥ 2 implies L = NL. ([44] is I. H. Sudborough, On tape-bounded
complexity classes and multihead finite automata, J. Comput. System Sci. 10 (1975) 62-76.)

## What `main` asserts

`main` is the yes answer: for some finite alphabet `Fin n` there is a language `L` that some
two-way two-head finite automaton accepts but no deterministic one accepts. A disproof of `main`
shows that every language accepted by a two-way two-head finite automaton is accepted by a
deterministic one, i.e. L(2DFA(2)) = L(2NFA(2)), which by Sudborough's theorem gives L = NL.
Conversely, since a deterministic automaton is a special nondeterministic one, `main` would
follow from L ≠ NL by the same theorem.

## Modelling choices

* Alphabet: `Fin n` for some `n : ℕ`; every finite alphabet is in bijection with some `Fin n`.
  A language is a set of finite words, Mathlib's `Language (Fin n)`, and both automata in `main`
  read words over that same alphabet. (`n = 0` is allowed; it cannot be a witness.)
* Tape: the squares of ⊢ w ⊣ are numbered `0, 1, …, |w| + 1`; square `0` holds ⊢, square `i`
  with `1 ≤ i ≤ |w|` holds the `i`-th letter of `w`, and square `|w| + 1` holds ⊣ (`tapeSymbol`).
* Automaton (Definition 1 of the source with k = 2): finitely many states `Fin numStates`, a start
  state, a set of accepting states, and a transition function `delta` sending a state and the
  pair of scanned symbols (under head 1, under head 2) to a set of moves (new state, move of head
  1, move of head 2). A head move is `-1` (left), `0` (stay) or `1` (right), Mathlib's
  `SignType`. A transition that the source leaves undefined is the empty set here; every value of
  `delta` is automatically finite. `delta` sees only the state and the scanned symbols, never the
  head positions, so the heads cannot tell whether they coincide.
* As in the source, a head scanning ⊢ never moves left and a head scanning ⊣ never moves right
  (`delta_endmarkers`), so both heads always stay on ⊢ w ⊣.
* Deterministic, as in the source (every value of the transition function is undefined or a
  singleton): every value of `delta` has at most one element (`Set.Subsingleton`).
* Computation: a configuration is (state, square of head 1, square of head 2) and a step applies
  one move that `delta` offers for the current state and the two scanned symbols (`Step`). The
  automaton starts in its start state with both heads on ⊢ (square `0`) and accepts `w` iff some
  finite computation, possibly of length zero, reaches a configuration with an accepting state.
* Two differences from the formal Definition 1 of the source, neither of which changes the class
  of languages of two-way two-head automata or the class of languages of deterministic ones:
  (1) the initial configuration of the source has both heads on square `1` (the first input
  square, or ⊣ for the empty word), although its text says that the heads start on the first
  square of the tape; one extra deterministic step at the start (both heads right from ⊢, or both
  heads left from square `1`, from a new start state) converts either convention into the other.
  (2) The source accepts when a computation halts (no move defined) in an accepting state;
  deleting all moves out of accepting states turns acceptance on reaching an accepting state into
  acceptance on halting in one, and the converse is obtained by making a new state the only
  accepting state and adding a move into it (both heads staying) wherever an old accepting state
  has no move. Each conversion keeps the language and keeps a deterministic automaton
  deterministic.
-/

namespace OMA.S_two_head_two_way_nondeterminism

/-- The symbols on the tape: the left endmarker ⊢ (`lend`), the right endmarker ⊣ (`rend`), or a
letter of the input alphabet `α`. -/
inductive TapeSym (α : Type) where
  | lend : TapeSym α
  | rend : TapeSym α
  | letter : α → TapeSym α

/-- The symbol in square `i` of the tape ⊢ w ⊣: square `0` holds ⊢, square `i` with
`1 ≤ i ≤ |w|` holds the `i`-th letter `w[i - 1]` of `w`, and square `|w| + 1` holds ⊣ (heads
never go beyond square `|w| + 1`). -/
def tapeSymbol {α : Type} (w : List α) (i : ℕ) : TapeSym α :=
  if i = 0 then .lend else
    match w[i - 1]? with
    | some a => .letter a
    | none => .rend

/-- A (nondeterministic) two-way two-head finite automaton with input alphabet `α`: states
`Fin numStates`, a start state, accepting states, and a transition function `delta` giving, for
the current state and the symbols under head 1 and head 2, the set of possible moves
(new state, move of head 1, move of head 2), each head move being `-1` (left), `0` (stay) or
`1` (right). A head on ⊢ never moves left and a head on ⊣ never moves right. -/
structure TwoHeadAutomaton (α : Type) where
  /-- the number of states; the states are `Fin numStates` -/
  numStates : ℕ
  /-- the start state -/
  start : Fin numStates
  /-- the accepting states -/
  accept : Set (Fin numStates)
  /-- the transition function: (state, symbol under head 1, symbol under head 2) to the set of
  possible moves (new state, move of head 1, move of head 2) -/
  delta : Fin numStates → TapeSym α → TapeSym α → Set (Fin numStates × SignType × SignType)
  /-- a head scanning ⊢ never moves left and a head scanning ⊣ never moves right -/
  delta_endmarkers : ∀ q a b t, t ∈ delta q a b →
    (a = .lend → t.2.1 ≠ -1) ∧ (a = .rend → t.2.1 ≠ 1) ∧
    (b = .lend → t.2.2 ≠ -1) ∧ (b = .rend → t.2.2 ≠ 1)

namespace TwoHeadAutomaton

variable {α : Type}

/-- One step of `M` on input `w` between configurations (state, square of head 1, square of
head 2): from `(q, i, j)` to `(q', i + d₁, j + d₂)` when `(q', d₁, d₂)` is a move that `delta`
offers in state `q` with the symbols of squares `i` and `j` under the two heads. -/
def Step (M : TwoHeadAutomaton α) (w : List α) (c c' : Fin M.numStates × ℕ × ℕ) : Prop :=
  ∃ d₁ d₂ : SignType,
    (c'.1, d₁, d₂) ∈ M.delta c.1 (tapeSymbol w c.2.1) (tapeSymbol w c.2.2) ∧
    (c'.2.1 : ℤ) = c.2.1 + d₁ ∧ (c'.2.2 : ℤ) = c.2.2 + d₂

/-- The language of `M`: the words `w` on which some computation from the start state with both
heads on ⊢ (square `0`) reaches an accepting state. -/
def accepts (M : TwoHeadAutomaton α) : Language α :=
  {w | ∃ c, Relation.ReflTransGen (M.Step w) (M.start, 0, 0) c ∧ c.1 ∈ M.accept}

/-- `M` is deterministic: for every state and pair of scanned symbols at most one move is
possible. -/
def IsDeterministic (M : TwoHeadAutomaton α) : Prop :=
  ∀ q a b, (M.delta q a b).Subsingleton

end TwoHeadAutomaton

/-- Yes answer: over some finite alphabet there is a language accepted by a nondeterministic
two-way two-head finite automaton but by no deterministic one. -/
theorem main : ∃ (n : ℕ) (L : Language (Fin n)),
    (∃ M : TwoHeadAutomaton (Fin n), M.accepts = L) ∧
    ¬ ∃ M : TwoHeadAutomaton (Fin n), M.IsDeterministic ∧ M.accepts = L := by
  sorry

end OMA.S_two_head_two_way_nondeterminism

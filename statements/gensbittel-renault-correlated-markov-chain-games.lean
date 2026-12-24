import Mathlib

/-!
# Limit value of Markov chain games with correlated private chains on both sides

Source: https://arxiv.org/abs/1210.7221 (F. Gensbittel and J. Renault, The value of Markov
chain games with incomplete information on both sides, Math. Oper. Res. 40 (2015),
https://doi.org/10.1287/moor.2014.0697), Section 7 (Open Questions).
Credit: @happyc0der

## The source claim

Section 7 of the source: An important extension of repeated games with incomplete
information on both sides is the case of general, possibly correlated, probabilities for the
initial pair of states (k, l). The results of Mertens and Zamir [16] were actually stated
within this more general framework. This suggests the following generalization of our model:
we are given an initial probability π ∈ Δ(K × L) and a Markov chain z_t = (k_t, l_t) with
values in K × L. At each stage, Player 1 observes k_t and Player 2 observes l_t. It is still
possible to define the appropriate notion of convex and concave hull as done by Mertens and
Zamir. However, the definition of a non-revealing strategy should be adapted. Indeed, even if
Player 1 does not use his information on the state, the beliefs of Player 2 on the recurrence
classes of the chain z_t may evolve. This is left for future research.

The model is that of Section 2 of the source, with one Markov chain on K × L in place of two
independent chains on K and on L. K, L (states) and I, J (actions) are finite nonempty sets
and g : K × L × I × J → [-1, 1] is the payoff to Player 1. At every stage t ≥ 1, Player 1
observes k_t and Player 2 observes l_t, then they choose i_t ∈ I and j_t ∈ J simultaneously,
then (i_t, j_t) is publicly observed. The payoff g(k_t, l_t, i_t, j_t) is not observed. A
behaviour strategy of Player 1 is a sequence of maps σ_t : H_{t-1} × K^t → Δ(I) with
H_{t-1} = (I × J)^{t-1}, and likewise for Player 2 with L and J. v_T(π) is the value of the
T-stage game whose payoff is E[(1/T) Σ_{t=1}^{T} g(k_t, l_t, i_t, j_t)].

Question (as posed on the problem page): does lim_{T → ∞} v_T(π) exist for every such game
and every π?

Direction: the source states no conjecture. `main` asserts YES, the answer in the two cases
the source builds on (states drawn once and then fixed: Mertens and Zamir; independent chains:
Theorem 2.2 of the source). A disproof of `main` answers the question NO.

## Modelling choices

* `K L I J : Type` are arbitrary finite nonempty types. `DecidableEq` on `K` and `L` is only
  there because Mathlib's `Matrix.rowStochastic` asks for it; it changes nothing.
* The payoff is `g : K → L → I → J → ℝ` with all values in `Set.Icc (-1) 1`, as in the source.
* The chain `z_t = (k_t, l_t)` has an arbitrary transition matrix
  `P ∈ Matrix.rowStochastic ℝ (K × L)` (nonnegative entries, every row sums to 1), where
  `P z z'` is the probability to move from `z` to `z'`, and an arbitrary initial law
  `π ∈ stdSimplex ℝ (K × L)`. The transitions do not depend on the actions (as in the source).
  No independence between the two components is assumed.
* `BehaviourStrategy S I J A` maps a list of own states (the current state first) and a list
  of past action pairs (the most recent first) to a point of `stdSimplex ℝ A`. Player 1 uses
  `BehaviourStrategy K I J I`, Player 2 uses `BehaviourStrategy L I J J`. So at stage t each
  player sees his own states up to stage t and all past action pairs, and nothing else
  (perfect recall; no payoffs, no states of the other player). The maps are defined on lists
  of every length; only the values at a state list of length t together with an action list
  of length t - 1 are ever used, and every behaviour strategy of the source extends to such a
  map, so suprema and infima over these maps are those over the strategies of the source.
* `totalPayoff g P σ τ n hk hl ha z` is the expected sum of the payoffs of the next `n`
  stages when the current state is `z`, the state lists are `hk` and `hl` and the past
  action pairs are `ha`: the actions `i` and `j` are drawn independently from `σ hk ha` and
  `τ hl ha`, the payoff `g z.1 z.2 i j` is collected, and the state moves to `z'` with
  probability `P z z'`. This is the expectation under the law of the play
  π(z_1) σ_1(i_1) τ_1(j_1) P(z_1, z_2) σ_2(i_2) τ_2(j_2) ... computed backwards.
  `avgPayoff g P π T σ τ` is `(1/T)` times its expectation over `z_1 ∼ π`, that is
  E[(1/T) Σ_{t=1}^{T} g(k_t, l_t, i_t, j_t)].
* `lowerValue` is the maxmin `⨆ σ, ⨅ τ` and `upperValue` the minmax `⨅ τ, ⨆ σ` of the
  T-stage game in behaviour strategies. The T-stage game is a finite game with perfect recall,
  so by Kuhn's theorem and von Neumann's minimax theorem both are equal to v_T(π) for every
  T ≥ 1. `main` asserts that both converge to one common limit; this is equivalent to the
  existence of lim v_T(π), without relying on the minimax theorem (which Mathlib does not
  have in this form). The average payoffs lie in [-1, 1] and both strategy types are
  nonempty, so the real suprema and infima are genuine (no junk values).
* At `T = 0` the average payoff is `0` (Lean has `0⁻¹ = 0`); one term does not affect a limit.

## Status

Open. Known cases: the states are drawn once from π and then fixed (`P = 1`): Mertens and
Zamir (1971); independent chains (`P` the Kronecker product of chains on `K` and on `L`, and
`π` a product law): Theorem 2.2 of the source; one-sided information (`L` a singleton):
Renault (2006). The problem page reports no later resolution.
-/

namespace OMA.S_gensbittel_renault_correlated_markov_chain_games

open Filter Topology

/-- A behaviour strategy of a player whose private states lie in `S` and whose actions lie
in `A`, when the public action pairs lie in `I × J`: it maps the list of his states so far
(the current state first) and the list of past action pairs (the most recent first) to a
mixed action, a point of the standard simplex on `A`. -/
def BehaviourStrategy (S I J A : Type) [Fintype A] : Type :=
  {σ : List S → List (I × J) → A → ℝ // ∀ hs ha, σ hs ha ∈ stdSimplex ℝ A}

variable {K L I J : Type} [Fintype K] [Fintype L] [Fintype I] [Fintype J]

/-- The expected sum of the payoffs of the next `n` stages, when the current state is `z`,
Player 1's state list is `hk` (current state first), Player 2's state list is `hl` (current
state first) and the past action pairs are `ha` (most recent first). At each stage the
actions `i`, `j` are drawn independently from `σ hk ha` and `τ hl ha`, the payoff
`g z.1 z.2 i j` is collected and the state moves to `z'` with probability `P z z'`. -/
noncomputable def totalPayoff (g : K → L → I → J → ℝ) (P : Matrix (K × L) (K × L) ℝ)
    (σ : BehaviourStrategy K I J I) (τ : BehaviourStrategy L I J J) :
    ℕ → List K → List L → List (I × J) → K × L → ℝ
  | 0, _, _, _, _ => 0
  | n + 1, hk, hl, ha, z => ∑ i, ∑ j, σ.1 hk ha i * τ.1 hl ha j *
      (g z.1 z.2 i j +
        ∑ z', P z z' * totalPayoff g P σ τ n (z'.1 :: hk) (z'.2 :: hl) ((i, j) :: ha) z')

/-- The expected average payoff of the first `T` stages,
E[(1/T) Σ_{t=1}^{T} g(k_t, l_t, i_t, j_t)], when the initial state `z_1 = (k_1, l_1)` has
law `π`. -/
noncomputable def avgPayoff (g : K → L → I → J → ℝ) (P : Matrix (K × L) (K × L) ℝ)
    (π : K × L → ℝ) (T : ℕ) (σ : BehaviourStrategy K I J I) (τ : BehaviourStrategy L I J J) :
    ℝ :=
  (T : ℝ)⁻¹ * ∑ z, π z * totalPayoff g P σ τ T [z.1] [z.2] [] z

/-- The maxmin of the `T`-stage game in behaviour strategies. It is equal to the value
v_T(π) by Kuhn's theorem and von Neumann's minimax theorem. -/
noncomputable def lowerValue (g : K → L → I → J → ℝ) (P : Matrix (K × L) (K × L) ℝ)
    (π : K × L → ℝ) (T : ℕ) : ℝ :=
  ⨆ σ : BehaviourStrategy K I J I, ⨅ τ : BehaviourStrategy L I J J, avgPayoff g P π T σ τ

/-- The minmax of the `T`-stage game in behaviour strategies. It is equal to the value
v_T(π) by Kuhn's theorem and von Neumann's minimax theorem. -/
noncomputable def upperValue (g : K → L → I → J → ℝ) (P : Matrix (K × L) (K × L) ℝ)
    (π : K × L → ℝ) (T : ℕ) : ℝ :=
  ⨅ τ : BehaviourStrategy L I J J, ⨆ σ : BehaviourStrategy K I J I, avgPayoff g P π T σ τ

/-- Gensbittel and Renault, Section 7, in the form asked on the problem page: for all finite
nonempty `K`, `L`, `I`, `J`, every payoff `g` with values in [-1, 1], every transition matrix
`P` on `K × L` and every initial law `π`, the values v_T(π) of the `T`-stage games converge as
`T → ∞` (stated for the maxmin and the minmax, which both equal v_T(π)). -/
theorem main : ∀ (K L I J : Type) [Fintype K] [Fintype L] [Fintype I] [Fintype J]
    [DecidableEq K] [DecidableEq L] [Nonempty K] [Nonempty L] [Nonempty I] [Nonempty J]
    (g : K → L → I → J → ℝ), (∀ k l i j, g k l i j ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ P : Matrix (K × L) (K × L) ℝ, P ∈ Matrix.rowStochastic ℝ (K × L) →
    ∀ π ∈ stdSimplex ℝ (K × L),
    ∃ ℓ : ℝ, Tendsto (fun T : ℕ => lowerValue g P π T) atTop (𝓝 ℓ) ∧
      Tendsto (fun T : ℕ => upperValue g P π T) atTop (𝓝 ℓ) := by
  sorry

end OMA.S_gensbittel_renault_correlated_markov_chain_games

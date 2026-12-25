import Mathlib

/-!
# Boundedness Conjecture for weakly reversible mass-action systems

Source: D. F. Anderson, Boundedness of trajectories for weakly reversible, single linkage class
reaction systems, https://arxiv.org/abs/1104.4992 (Section 1.1, Definitions 2.1-2.4, equation (4),
Theorem 3.12); as posed on Left to Solve (community proposal crnt-boundedness-conjecture).
Problem: https://lefttosolve.com/p/crnt-boundedness-conjecture
Credit: @happyc0der

The source, Section 1.1. Definition 1.2: for t ≥ 0 denoting time, let φ(t, x0) be a trajectory
of a dynamical system in R^N with initial condition x0. A trajectory φ(t, x0) is said to be
bounded if lim sup_{t → ∞} |φ(t, x0)| < ∞. A dynamical system is said to have bounded
trajectories if each trajectory is bounded. Boundedness Conjecture: any weakly reversible
reaction network with mass-action kinetics has bounded trajectories. The source adds that none
of its conjectures make any assumption on the choice of rate constants, and its Theorem 3.12
proves the single linkage class case in the form lim sup_{t → ∞} |φ(t, x0)| < ∞ for each x0 in
the open positive orthant.

The question as posed on the site: for every weakly reversible network, all positive rate
constants and every solution x(t) of dx/dt = Σ_{y → y'} k_{y → y'} x^y (y' - y) with x(0) in the
open positive orthant, is there M with ‖x(t)‖ ≤ M for all t ≥ 0?

Status: open. Anderson proves the single linkage class case. Craciun, Nazarov and Pantea
(https://arxiv.org/abs/1010.3050) prove that two-species weakly reversible mass-action systems
are persistent and permanent, and permanence implies bounded trajectories. Yu and Craciun
(https://arxiv.org/abs/1805.10371, Section 4) state the Permanence Conjecture (every weakly
reversible mass-action system is permanent), which implies this one, and say it has only been
proved for two-dimensional systems. The site also records an unrefereed manuscript of September
2026 that claims a full proof; the site lists the problem as open pending verification.

Direction: `main` asserts the conjecture. A disproof of `main` is a weakly reversible network,
positive rate constants and a positive initial state whose solution is unbounded on [0, ∞) or
blows up in finite time.

Modelling choices.
* Species are `Fin n` (n = 0 is allowed and trivial). A complex is a vector y : Fin n → ℕ of
  stoichiometric coefficients; the zero complex is allowed (inputs and outputs, as in the
  source). The network is a finite set `R` of reactions (y, y') with y ≠ y' (condition 2 of
  Definition 2.1 of the source: no trivial reaction). Conditions 1 and 3 there (every species
  occurs in some complex, every complex occurs in some reaction) are not imposed: the complexes
  are the ones occurring in `R`, and a species occurring in no complex has constant
  concentration and enters every monomial with exponent 0, so for such a network the
  conclusion is equivalent to the conclusion for the network with that species deleted (same
  reaction graph, same weak reversibility).
* Weakly reversible (`WeaklyReversible R`): for every reaction (y, y') in `R` there is a
  directed path of reactions from y' back to y (`Relation.TransGen`), that is, every reaction
  lies on a directed cycle of the reaction graph. This is the site's wording, and the source
  (after Definition 2.4) states it is equivalent to its definition (each linkage class of the
  reaction diagram is strongly connected).
* Rate constants: any `k` on pairs of complexes with `0 < k r` for every r in `R`; only these
  values enter the field. They are constants (plain mass action, not the bounded time-dependent
  kinetics that the source also treats).
* Mass action (`massActionField`): f(x) = Σ_{(y, y') ∈ R} k(y, y') x^y (y' - y), where
  x^y = Π_i x_i ^ y_i with natural exponents (so 0^0 = 1, as in the source) and y' - y is
  computed in ℝ. This is equation (4) of the source. The field is a polynomial map on ℝ^n.
* Initial states: x₀ with every coordinate positive, as on the site and in Theorem 3.12 of the
  source, which says the system has bounded trajectories when this holds for each x0 in the
  open positive orthant. Boundary initial states are not included.
* Solutions: `x : ℝ → Fin n → ℝ` with `x 0 = x₀` and, at every t in [0, T),
  `HasDerivWithinAt x (massActionField R k (x t)) (Set.Ici 0) t`: a right derivative at 0 and
  the ordinary derivative on (0, T). Only the values of x on [0, T) matter. Positivity of x is
  not assumed: a solution starting in the open positive orthant stays in it (the source recalls
  this, citing Sontag, Lemma 2.1), so this is the same set of trajectories.
* Boundedness: one bound M for all such local solutions, for every T. The field is polynomial,
  hence locally Lipschitz, so solutions are unique and every local solution is a restriction of
  the maximal solution from x₀. By the blow-up alternative, the conclusion of `main` for given
  `R`, `k`, `x₀` is therefore equivalent to: the maximal solution from x₀ is defined for all
  t ≥ 0 and is bounded there. A finite-time blow-up makes the conclusion false (it is not
  satisfied vacuously), and for a solution defined for all t ≥ 0, sup over t ≥ 0 of ‖x t‖ < ∞
  is the same as the source's lim sup_{t → ∞} |x(t)| < ∞ (continuity on each [0, T]).
* M may depend on the network, the rate constants and the initial state, as in the source,
  but it is chosen before T: with the order of T and M swapped, a solution defined for all
  t ≥ 0 but unbounded as t → ∞ would satisfy the conclusion.
  ‖·‖ is the sup norm of `Fin n → ℝ`; all norms on ℝ^n are equivalent.
-/

namespace OMA.S_crnt_boundedness_conjecture

/-- Weak reversibility of the reaction set `R`: for every reaction y → y' in `R` there is a
directed path of reactions of `R` from y' back to y, so every reaction lies on a directed cycle
of the reaction graph (vertices the complexes, edges the reactions). -/
def WeaklyReversible {n : ℕ} (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  ∀ r ∈ R, Relation.TransGen (fun y y' => (y, y') ∈ R) r.2 r.1

/-- The mass-action vector field of the reactions `R` with rate constants `k` at the
concentration vector `x`: the sum over the reactions y → y' in `R` of
`k (y, y') * x ^ y` times the reaction vector y' - y, where `x ^ y` is the product over the
species i of `x i ^ y i` (natural exponents, so 0^0 = 1). -/
noncomputable def massActionField {n : ℕ} (R : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
    (k : (Fin n → ℕ) × (Fin n → ℕ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ∑ r ∈ R, (k r * ∏ i, x i ^ r.1 i) • fun i => (r.2 i : ℝ) - (r.1 i : ℝ)

/-- Boundedness Conjecture (Anderson 2011): for every weakly reversible network (reactions
y → y' with y ≠ y'), all positive rate constants and every initial state in the open positive
orthant, there is one bound M on the sup norm of every solution of the mass-action system
started there, on every interval [0, T) on which it is defined. Equivalently, the solution
exists for all t ≥ 0 and is bounded; finite-time blow-up counts as unbounded. -/
theorem main :
    ∀ (n : ℕ) (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))),
      (∀ r ∈ R, r.1 ≠ r.2) → WeaklyReversible R →
      ∀ k : (Fin n → ℕ) × (Fin n → ℕ) → ℝ, (∀ r ∈ R, 0 < k r) →
      ∀ x₀ : Fin n → ℝ, (∀ i, 0 < x₀ i) →
      ∃ M : ℝ, ∀ (T : ℝ) (x : ℝ → Fin n → ℝ), x 0 = x₀ →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (massActionField R k (x t)) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ico 0 T, ‖x t‖ ≤ M := by
  sorry

end OMA.S_crnt_boundedness_conjecture

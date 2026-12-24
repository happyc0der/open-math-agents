import Mathlib

/-!
# Turán threshold for colored unavoidable patterns

Source: https://arxiv.org/abs/1912.06302, Conjecture 1.5 of
*Colored unavoidable patterns and balanceable graphs*,
by Matt Bowen, Adriana Hansberg, Amanda Montejano, and Alp Müyesser.

Definitions of the source. For positive integers `k, t, r`, an `r`-edge-colored complete graph
`H = K_{kt}` belongs to the family `F_t^r` if its vertex set has a partition into `k` parts
`V_1, ..., V_k` of size `t` such that (1) every `H[V_i]` and every `H[V_i × V_j]` is
monochromatic, (2) all `r` colors are present in `H`, and (3) for no `i` are all `r` colors
present in `H - V_i`. For a family `F`, `ex_r(K_n, F)` is the least integer `m` such that every
`r`-edge-coloring of `K_n` with more than `m` edges in each of the `r` colors contains a member
of `F` (and `∞` if there is no such `m`).

Conjecture 1.5: for any `r ≥ 2` and `t ≥ 1` there is a constant `C = C(r, t)` such that
`ex_r(K_n, F_t^r) ≤ C n^(2 - 1/t)` for all large `n`. The source proves this with the exponent
`2 - 1/(t r^(r-1))` (Theorem 1.6); the case `r = 2` is a theorem of Girão and Narayanan.

Formalization notes:
* An `r`-edge-coloring of `K_n` is a symmetric `color : Fin n → Fin n → Fin r`; its diagonal is
  never read. `colorCount color c` is the number of edges of color `c`.
* `K_{kt}` has vertex set `Fin k × Fin t` with parts `V_i = {i} × Fin t`, and `InFamily`
  states conditions (1)-(3) for a coloring of it. As `K_{kt}` is complete, a copy of a member
  of `F_t^r` in the colored `K_n` is an injective map `φ : Fin k × Fin t → Fin n` whose induced
  coloring satisfies `InFamily`; this is `ContainsMember`. Condition (3) forces `k ≤ 2r`, so
  leaving `k` unbounded adds nothing.
* Edge counts are integers, so `ex_r(K_n, F_t^r) ≤ C n^(2 - 1/t)` says exactly that every
  coloring with more than `C n^(2 - 1/t)` edges in each color contains a member; `main` states
  this for all `n ≥ N`. The constant is taken positive, which changes nothing, since a larger
  `C` gives a weaker statement.

Correction: the previously merged `main` stated Proposition 3.2 of the source
(`bal_3(n, P_3) = 0`: a 3-colored `K_n`, `n ≥ 5`, using every color has a rainbow path with
three edges), a fact the source proves in four lines, instead of Conjecture 1.5, the open
conjecture of the abstract that is asked here. `main` now states Conjecture 1.5, using the new
definitions `InFamily`, `ContainsMember` and `colorCount`.
-/

namespace OMA.S_arxiv_1912_06302

/-- `InFamily r k t H`: the coloring `H` of the edges of the complete graph on the vertex set
`Fin k × Fin t`, with parts `V i = {i} × Fin t` of size `t`, satisfies the three conditions
defining the family `F_t^r`. `H p q` is read only for `p ≠ q`. -/
def InFamily (r k t : ℕ) (H : Fin k × Fin t → Fin k × Fin t → Fin r) : Prop :=
  -- (1) every `H[V i]` and every `H[V i × V j]` is monochromatic: the color of an edge
  -- depends only on the parts of its two ends
  (∃ f : Fin k → Fin k → Fin r, ∀ p q, p ≠ q → H p q = f p.1 q.1) ∧
  -- (2) all `r` colors are present in `H`
  (∀ c : Fin r, ∃ p q, p ≠ q ∧ H p q = c) ∧
  -- (3) for every part `i`, some color is absent from `H - V i`
  (∀ i : Fin k, ∃ c : Fin r, ∀ p q, p ≠ q → p.1 ≠ i → q.1 ≠ i → H p q ≠ c)

/-- The `r`-edge-colored `K_n` given by the symmetric function `color` contains a member of
`F_t^r`: some injective `φ` maps the vertices of `K_{kt}` into `K_n` so that the coloring it
induces is in `F_t^r`. -/
def ContainsMember (r t n : ℕ) (color : Fin n → Fin n → Fin r) : Prop :=
  ∃ (k : ℕ) (φ : Fin k × Fin t → Fin n), Function.Injective φ ∧
    InFamily r k t (fun p q => color (φ p) (φ q))

/-- The number of edges of `K_n` of color `c`, each edge `uv` counted once, with `u < v`. -/
def colorCount {n r : ℕ} (color : Fin n → Fin n → Fin r) (c : Fin r) : ℕ :=
  (Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ color uv.1 uv.2 = c)).card

theorem main : ∀ r t : ℕ, 2 ≤ r → 1 ≤ t →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ color : Fin n → Fin n → Fin r,
      (∀ u v, color u v = color v u) →
      (∀ c, C * (n : ℝ) ^ ((2 : ℝ) - 1 / (t : ℝ)) < (colorCount color c : ℝ)) →
      ContainsMember r t n color := by
  sorry

end OMA.S_arxiv_1912_06302

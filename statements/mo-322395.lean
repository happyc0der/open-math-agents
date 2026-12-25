import Mathlib

/-!
# Can a finitely generated algebra of rank-into-rank embeddings grow at rate $O(n\cdot\log(n))$?

Source: https://mathoverflow.net/questions/322395
Credit: @happyc0der

## The question (Joseph Van Name, MathOverflow 322395)

Let `E_λ` be the set of all elementary embeddings from `V_λ` to `V_λ`. For a non-trivial
`j ∈ E_λ`, `crit(j)` is the least ordinal `α` where `j(α) > α`. `E_λ` carries the
self-distributive operation `j * k = ⋃_{α<λ} j(k|V_α)`, and the source regards `E_λ` as an
algebraic structure with the operation `*`. For each limit ordinal `γ < λ`, `j ≡^γ k` holds if
and only if `j(x) ∩ V_γ = k(x) ∩ V_γ` for each `x ∈ V_γ`. For a finitely generated
subalgebra `X`, `crit_n(X)` is the `n`-th element of `{crit(j) | j ∈ X}`; by a theorem quoted
in the question this set has order type `ω`, and `X/≡^γ` is finite for every limit `γ < λ`.
The question asks:

  Does there exist a cardinal `λ` and a finitely generated subalgebra `X ⊆ E_λ` along with a
  `δ > 0` where for all `n > 0`, we have `|X/≡^{crit_n(X)}| < δ·n·log(n)`?

The title asks whether such an algebra can grow at rate `O(n·log(n))`.

## Direction

`main` asserts the positive answer, which the asker expects: their computer experiments
suggest that growth `O(n·log(n))` is possible. A disproof of `main` answers the question in
the negative. A witness for `main` contains a non-trivial elementary embedding `V_λ → V_λ`
(a rank-into-rank embedding), whose existence is a large-cardinal hypothesis that Lean cannot
prove. So a proof of `main` is out of reach in Lean, while a disproof is possible if the answer
is negative; `main` is nonetheless the literal question (the merged statement
wp-reinhardt-cardinals is in the same position).

## Modelling choices

* Sets are `ZFSet.{0}`, Lean's model of ZFC. `V_λ` is `ZFSet.vonNeumann λ`, the sets of rank
  below `λ`, with the true membership relation, as a structure for the language `setLang` with
  one binary relation symbol (the same encoding as the merged statements/mo-320507.lean). `E_λ`
  is `Emb λ`, Mathlib's elementary embeddings: all first-order formulas with parameters are
  preserved. As in the source, `E_λ` contains the identity.
* The source says cardinal `λ`. We take `c : Cardinal.{0}` with `ℵ₀ ≤ c` and `λ = c.ord`. An
  infinite cardinal is a limit ordinal, which the definition of `*` needs (`k|V_α ∈ V_λ`). For a
  finite cardinal (and for `λ = ω`) the identity is the only elementary embedding, so nothing
  is lost.
* `IsApp λ j k m` says `m = j * k`, in relational form (as in mo-320507): for all
  `x, y ∈ V_λ`, `m(x) = y` if and only if there are `α < λ` and `g ∈ V_λ` such that `g` is the
  graph `{(u, k(u)) | u ∈ V_α}` of `k|V_α`, written with Kuratowski pairs `ZFSet.pair`, and
  `(x, y) ∈ j(g)`. By Laver, `j * k` is again an elementary embedding, and `IsApp λ j k` holds
  for at most one `m`, so `genAlg λ G`, the inductive closure of `G` under `IsApp`, is the
  subalgebra `⟨G⟩` of `(E_λ, *)`. Only `*` is used, not composition, as in the source.
* Finitely generated: `X = ⟨G⟩` with `G` finite and nonempty, and every generator non-trivial
  (`∃ x, j x ≠ x`). Nonempty is needed: `G = ∅` gives the empty algebra, whose quotients have
  no classes, so the bound would hold vacuously; the source's growth function concerns
  algebras with `ω` critical points. The source defines `crit` only for non-trivial
  embeddings, and its theorems on `{crit(j) | j ∈ X}` presuppose that all of `X` is
  non-trivial; this follows from non-trivial generators because `crit(j * k) = j(crit(k))`.
  Adding the identity as a generator would change no count (`id * k = k`, `k * id = id`, and
  `id ≡^γ k` whenever `crit(k) ≥ γ`), but Lean would give it the junk critical point `0`.
* `crit j` is the infimum of the ordinals `α < λ` with `α ∈ j(α)`, where `α` is the von
  Neumann ordinal `α.toZFSet`. By elementarity `j(α)` is an ordinal, so `α ∈ j(α)` means
  `j(α) > α`. For non-trivial `j` such `α` exist and `crit j` is the least one; for the identity
  the set is empty and the value is the unused junk `0`.
* `crit_n(X)` is `Ordinal.enumOrd (crit '' X) n`, counting from `n = 0` (`crit_0(X)` is the
  least critical point). `enumOrd S n` is the least element of `S` above all earlier values, so
  for a set of order type `ω` it is the `n`-th element in increasing order. Counting from `1`
  instead would shift `f(n) = |X/≡^{crit_n(X)}|` by one index, which does not affect the
  existence of `δ` (`(n+1)·log(n+1) ≤ 3·n·log(n)` for `n ≥ 2`, and one extra value can be
  absorbed into `δ`).
* `Cong λ γ j k` is `j ≡^γ k` exactly as in the source; `X/≡^γ` is the quotient of the subtype
  `X` by it, and its size is `Nat.card`. The source defines `≡^γ` for limit `γ < λ`; critical
  points are measurable cardinals below `λ`, so each `crit_n(X)` lies in that range.
* The conjunct `Finite (...)` blocks the junk value `Nat.card = 0` of an infinite type, which
  would make the bound trivial. It does not change the question: by the source's first theorem
  (whose `E_λ/≡^γ` must be read as `X/≡^γ`), `X/≡^γ` is finite for finitely generated `X` and
  limit `γ < λ`.
* `n > 1` instead of the source's `n > 0`: at `n = 1` the bound reads
  `|X/≡^{crit_1(X)}| < δ·1·log(1) = 0`, false for every `X`, so the literal question is
  trivially negative. The asker's own versions of the question with `r` generators use `n > 1`,
  as does the Left to Solve statement, and with `n > 1` finitely many initial values are
  absorbed into `δ`, so `main` says `f(n) = O(n·log(n))`, as in the title. `log` is the natural
  logarithm; another base only rescales `δ`.
* Not included: the variants (the difference bound `f(n+1) - f(n) < δ·log(n)`, a prescribed
  number `r` of generators, `f(n) = O(a^n)` for all `a > 1` or `O(n^d)`), the remark on
  polynomial-time computability, and the purely algebraic reformulation, which the source does
  not spell out.
-/

namespace OMA.S_mo_322395

open FirstOrder

/-- The first-order language of set theory, with a single binary relation symbol `∈`. -/
def setLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The cumulative hierarchy stage `V_lam` as a subtype of `ZFSet`. -/
abbrev VStage (lam : Ordinal.{0}) : Type 1 :=
  { x : ZFSet.{0} // x ∈ ZFSet.vonNeumann lam }

/-- The standard membership structure on `V_lam`. -/
instance instSetStructure (lam : Ordinal.{0}) : setLang.Structure (VStage lam) where
  funMap := fun {_} f => f.elim
  RelMap := fun {n} r v =>
    match n, r with
    | 2, () => (v 0).val ∈ (v 1).val
    | 0, r => r.elim
    | 1, r => r.elim
    | _ + 3, r => r.elim

/-- `E_lam`: all elementary embeddings `V_lam → V_lam` (the identity included). -/
abbrev Emb (lam : Ordinal.{0}) : Type 1 := VStage lam ↪ₑ[setLang] VStage lam

/-- The relation `m = j * k`, where `j * k = ⋃_{α < lam} j(k |_{V_α})`: `m(x) = y` if and only
if `(x, y) ∈ j(g)` for some `α < lam`, where `g ∈ V_lam` is the graph of `k |_{V_α}`. -/
def IsApp (lam : Ordinal.{0}) (j k m : Emb lam) : Prop :=
  ∀ x y : VStage lam,
    m x = y ↔
      ∃ α : Ordinal.{0}, α < lam ∧
        ∃ g : VStage lam,
          (∀ z : ZFSet.{0}, z ∈ g.val ↔
            ∃ u : VStage lam, u.val ∈ ZFSet.vonNeumann α ∧
              z = ZFSet.pair u.val (k u).val) ∧
          ZFSet.pair x.val y.val ∈ (j g).val

/-- Membership in the closure of `G` under the application operation `*`. -/
inductive InGen (lam : Ordinal.{0}) (G : Set (Emb lam)) : Emb lam → Prop
  | gen {j : Emb lam} : j ∈ G → InGen lam G j
  | app {a b c : Emb lam} : InGen lam G a → InGen lam G b → IsApp lam a b c → InGen lam G c

/-- The subalgebra `⟨G⟩` of `(E_lam, *)` generated by `G`. -/
def genAlg (lam : Ordinal.{0}) (G : Set (Emb lam)) : Set (Emb lam) :=
  {j | InGen lam G j}

/-- `crit j`: the least ordinal `α < lam` with `j(α) > α`, i.e. `α ∈ j(α)` for the von Neumann
ordinal `α`. For the identity the set is empty and the value is the junk value `0`. -/
noncomputable def crit {lam : Ordinal.{0}} (j : Emb lam) : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | ∃ h : α.toZFSet ∈ ZFSet.vonNeumann lam,
    α.toZFSet ∈ (j ⟨α.toZFSet, h⟩).val}

/-- `crit_n(X)`: the `n`-th element, in increasing order and counting from `0`, of
`{crit j | j ∈ X}`. -/
noncomputable def critN {lam : Ordinal.{0}} (X : Set (Emb lam)) (n : ℕ) : Ordinal.{0} :=
  Ordinal.enumOrd (crit '' X) n

/-- `j ≡^γ k`: `j(x) ∩ V_γ = k(x) ∩ V_γ` for every `x ∈ V_γ`. -/
def Cong (lam γ : Ordinal.{0}) (j k : Emb lam) : Prop :=
  ∀ x : VStage lam, x.val ∈ ZFSet.vonNeumann γ →
    (j x).val ∩ ZFSet.vonNeumann γ = (k x).val ∩ ZFSet.vonNeumann γ

/-- The equivalence relation `≡^γ` restricted to `X`. -/
def congSetoid (lam γ : Ordinal.{0}) (X : Set (Emb lam)) : Setoid X where
  r j k := Cong lam γ j.val k.val
  iseqv := ⟨fun _ _ _ => rfl, fun h x hx => (h x hx).symm,
    fun h₁ h₂ x hx => (h₁ x hx).trans (h₂ x hx)⟩

/-- The quotient `X / ≡^{crit_n(X)}`. -/
abbrev QuotCrit (lam : Ordinal.{0}) (X : Set (Emb lam)) (n : ℕ) : Type 1 :=
  Quotient (congSetoid lam (critN X n) X)

/-- There are an infinite cardinal `λ`, a finite nonempty set `G` of non-trivial elementary
embeddings `V_λ → V_λ` generating the subalgebra `X = ⟨G⟩` of `(E_λ, *)`, and `δ > 0` such that
for every `n > 1` the quotient `X / ≡^{crit_n(X)}` is finite with fewer than `δ·n·log(n)`
classes. -/
theorem main :
    ∃ (c : Cardinal.{0}) (G : Set (Emb c.ord)),
      Cardinal.aleph0 ≤ c ∧ G.Finite ∧ G.Nonempty ∧ (∀ j ∈ G, ∃ x, j x ≠ x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 < n →
        Finite (QuotCrit c.ord (genAlg c.ord G) n) ∧
        (Nat.card (QuotCrit c.ord (genAlg c.ord G) n) : ℝ) < δ * n * Real.log n := by
  sorry

end OMA.S_mo_322395

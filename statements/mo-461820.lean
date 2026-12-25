import Mathlib

/-!
# Comparing notions related to $(\infty,2)$-categories

Source: https://mathoverflow.net/questions/461820
Credit: @happyc0der

## The question (MathOverflow 461820, quoted closely)

The asker wants to show, as claimed in Remark 1.21 of Gagna, Harpaz and Lanari, On the
Equivalence of all Models of (infinity,2)-categories (arXiv 1911.01905), that an
(infinity,2)-category in the sense of Kerodon, identified with the scaled simplicial set given by
the underlying simplicial set along with its thin 2-cells, is a weak infinity-bicategory in the
sense of Lurie, (infinity,2)-Categories and the Goodwillie Calculus I (arXiv 0905.0462),
Definition 4.1.1. The question:

  I am having trouble in understanding why an (infinity,2)-category should lift against the
  following collection of generating scaled anodyne maps as given in (C), Definition 3.1.3 [of
  Lurie]. The inclusion (Λ^n_0 ⊔_{Δ^{0,1}} Δ^0, T) ⊆ (Δ^n ⊔_{Δ^{0,1}} Δ^0, T) where n > 2 and T
  is the collection of all degenerate 2-simplices of Δ^n ⊔_{Δ^{0,1}} Δ^0 together with the image
  of the simplex Δ^{0,1,n}.

The asker observes that axiom (3) of the Kerodon definition is very similar, but it asks for the
2-simplex {0,1,n} to be left-degenerate, which is stronger than the edge {0,1} being degenerate
(and the 2-simplex {0,1,n} being thin), so it does not apply directly; the asker can do n = 3.

## What `main` asserts

For every simplicial set `C` that is an infinity-bicategory in the sense of Kerodon (the question
cites Definition 5.5.1.3, the older number of what is now Definition 5.4.1.1, tag 01W9; the
axiom (3) quoted in the question is word for word the one at tag 01W9), and every `n ≥ 3`, the
scaled simplicial set (C, thin 2-simplices of C) has the extension property with respect to the
type (C) inclusion above: every map of scaled simplicial sets from the source extends along the
inclusion to a map of scaled simplicial sets from the target. This is the positive claim made by
Gagna, Harpaz and Lanari and expected by the asker; a disproof of `main` would show that the
claim fails.

## Modelling choices

* Simplicial sets are Mathlib's `SSet.{u}` (any universe). `Δ[n]` is the standard simplex,
  `Λ[n, i]` the Mathlib horn (the simplices of `Δ[n]` that miss some vertex other than `i`) and
  `Λ[n, i].ι` its inclusion into `Δ[n]`.
* Thin 2-simplices: Kerodon Definition 2.3.2.3 (tag 00AD), see `IsThinSimplex`.
* Left- and right-degenerate 2-simplices: Kerodon Example 1.1.2.8 (tag 04ZP), see
  `IsLeftDegenerate`, `IsRightDegenerate`.
* infinity-bicategories: Kerodon Definition 5.4.1.1 (tag 01W9), see `IsInftyBicategory`.
* Scaled simplicial sets (Lurie, Definition 3.1.1): a simplicial set with a set of 2-simplices,
  called thin, containing the degenerate ones; a map of scaled simplicial sets is a map of
  simplicial sets carrying thin 2-simplices to thin 2-simplices. No structure is introduced:
  `C` is scaled by `IsThinSimplex C` (as the asker says; it contains the degenerate 2-simplices
  by axiom (2)), and a map of scaled simplicial sets into `C` is written out as a map of
  simplicial sets together with the condition that the marked 2-simplices go to thin ones.
* The type (C) map: `Δ^{0,1} ⊆ Λ^n_0` is the edge `edge01` and `Δ^{0,1} → Δ^0` is `toPoint`.
  The source `Src n` and the target `Tgt n` are Mathlib pushouts in `SSet`, and `incl n` is the
  induced map between them (the inclusion of the source; it is a monomorphism).
* `thinT n` is the set T: the degenerate 2-simplices of the target together with the image of
  the triangle `Δ^{0,1,n}`. The source carries the restriction of T, written `thinTSrc n` as the
  preimage of T under `incl n` (the same convention as T ∩ Hom(Δ^2, Λ^n_i) in Lurie's type (A),
  and T|_L := T ∩ L_2 in Notation 1.16 of Gagna, Harpaz and Lanari).
* The extension property (Lurie, Definition 4.1.1): for every `f : Src n ⟶ C` carrying
  `thinTSrc n` to thin 2-simplices there is `g : Tgt n ⟶ C` carrying `thinT n` to thin
  2-simplices with `incl n ≫ g = f`.
* `n > 2` is written `3 ≤ n`.
* Unwound reading, for orientation only (it is not the Lean statement): maps out of the source
  pushout are maps `σ₀ : Λ[n, 0] ⟶ C` whose edge {0,1} is degenerate, maps send degenerate
  2-simplices to degenerate ones, which are thin by axiom (2), and for `n ≥ 3` all of T already
  lies in the source. So `main` says: every `σ₀ : Λ[n, 0] ⟶ C` whose edge {0,1} is degenerate
  and whose triangle {0,1,n} is thin extends to an n-simplex of `C`. Kerodon's axiom (3) gives
  this only when the triangle {0,1,n} is left-degenerate.
* Left out: the asker's second, open-ended question (what changes if type (C) in the definition
  of scaled anodyne maps is replaced by the maps whose triangle {0,1,n} is left-degenerate). It
  asks for an explanation, not for a statement that can be proved or disproved.

## Status

Open: the question has no answers or comments. Gagna, Harpaz and Lanari (Remark 1.21) say that
an infinity-bicategory in the Kerodon sense satisfies this family by definition; the asker points
out the gap above. When every 2-simplex of `C` is thin (for instance when `C` is an
infinity-category, Kerodon Proposition 5.4.1.2), the statement is Joyal's special outer horn
filling (Lurie, Remark 4.1.2).
-/

namespace OMA.S_mo_461820

open CategoryTheory Simplicial SSet Opposite Limits

universe u

/-- Kerodon Definition 2.3.2.3 (tag 00AD): a 2-simplex `σ` of `X` is thin if for every `m ≥ 3`
and `0 < i < m`, every map `f₀ : Λ[m, i] ⟶ X` sending the 2-simplex {i-1, i, i+1} of the horn to
`σ` extends to an m-simplex of `X`. Here `m = n + 3`; the 2-simplex {i-1, i, i+1} is Mathlib's
`horn.primitiveTriangle` with `k = i - 1` (its vertices are k, k+1, k+2). -/
def IsThinSimplex (X : SSet.{u}) (σ : X _⦋2⦌) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 4)) (h₀ : 0 < i) (hₙ : i < Fin.last (n + 3))
    (f₀ : (Λ[n + 3, i] : SSet.{u}) ⟶ X),
    f₀.app (op ⦋2⦌) (horn.primitiveTriangle i h₀ hₙ (i.val - 1)
      (by have := Fin.lt_def.mp hₙ; simp only [Fin.val_last] at this; omega)) = σ →
    ∃ f : Δ[n + 3] ⟶ X, Λ[n + 3, i].ι ≫ f = f₀

/-- Kerodon Example 1.1.2.8: a 2-simplex is left-degenerate if it is `s_0(e)` for an edge `e`.
Mathlib's `X.σ 0` is induced by the surjection [2] → [1] hitting 0 twice, so `X.σ 0 e` has
vertices (x, x, y) for `e : x → y`, which is Kerodon's `s_0`. -/
def IsLeftDegenerate (X : SSet.{u}) (σ : X _⦋2⦌) : Prop :=
  ∃ e : X _⦋1⦌, σ = X.σ 0 e

/-- Kerodon Example 1.1.2.8: a 2-simplex is right-degenerate if it is `s_1(e)` for an edge `e`
(vertices (x, y, y)). -/
def IsRightDegenerate (X : SSet.{u}) (σ : X _⦋2⦌) : Prop :=
  ∃ e : X _⦋1⦌, σ = X.σ 1 e

/-- The triangle of `Δ[n]` with vertices `a ≤ b ≤ c`, as a 2-simplex of the horn `Λ[n, i]`; it
lies in the horn because it misses the vertex `j`, which is different from `i`. -/
def hornTriangle (n : ℕ) (i a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c)
    (j : Fin (n + 1)) (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) :
    (Λ[n, i] : SSet.{u}) _⦋2⦌ :=
  ⟨stdSimplex.triangle a b c hab hbc, by
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hji, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    · exact hja hk.symm
    · exact hjb hk.symm
    · exact hjc hk.symm⟩

/-- The 2-simplex `N({0 < 1 < n})` of `Λ[n, 0]` (it misses the vertex 2 since `n ≥ 3`). -/
def tri01n (n : ℕ) (hn : 3 ≤ n) : (Λ[n, 0] : SSet.{u}) _⦋2⦌ :=
  hornTriangle n 0 0 ⟨1, by omega⟩ (Fin.last n) (Fin.zero_le _) (Fin.le_last _)
    ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)

/-- The 2-simplex `N({0 < n-1 < n})` of `Λ[n, n]` (it misses the vertex 1 since `n ≥ 3`). -/
def tri0n1n (n : ℕ) (hn : 3 ≤ n) : (Λ[n, Fin.last n] : SSet.{u}) _⦋2⦌ :=
  hornTriangle n (Fin.last n) 0 ⟨n - 1, by omega⟩ (Fin.last n) (Fin.zero_le _) (Fin.le_last _)
    ⟨1, by omega⟩ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

/-- Kerodon Definition 5.4.1.1 (tag 01W9): `C` is an infinity-bicategory if
(1) every map `Λ[2, 1] ⟶ C` extends to a thin 2-simplex of `C`;
(2) every degenerate 2-simplex of `C` is thin;
(3) for `n ≥ 3`, every `σ₀ : Λ[n, 0] ⟶ C` whose 2-simplex `σ₀|N({0 < 1 < n})` is left-degenerate
extends to an n-simplex of `C`;
(4) for `n ≥ 3`, every `σ₀ : Λ[n, n] ⟶ C` whose 2-simplex `σ₀|N({0 < n-1 < n})` is
right-degenerate extends to an n-simplex of `C`. -/
def IsInftyBicategory (C : SSet.{u}) : Prop :=
  (∀ f₀ : (Λ[2, 1] : SSet.{u}) ⟶ C,
      ∃ σ : C _⦋2⦌, IsThinSimplex C σ ∧ Λ[2, 1].ι ≫ yonedaEquiv.symm σ = f₀) ∧
  (∀ σ ∈ C.degenerate 2, IsThinSimplex C σ) ∧
  (∀ (n : ℕ) (hn : 3 ≤ n) (σ₀ : (Λ[n, 0] : SSet.{u}) ⟶ C),
      IsLeftDegenerate C (σ₀.app (op ⦋2⦌) (tri01n n hn)) →
      ∃ σ : Δ[n] ⟶ C, Λ[n, 0].ι ≫ σ = σ₀) ∧
  (∀ (n : ℕ) (hn : 3 ≤ n) (σ₀ : (Λ[n, Fin.last n] : SSet.{u}) ⟶ C),
      IsRightDegenerate C (σ₀.app (op ⦋2⦌) (tri0n1n n hn)) →
      ∃ σ : Δ[n] ⟶ C, Λ[n, Fin.last n].ι ≫ σ = σ₀)

/-- The inclusion `Δ^{0,1} ⊆ Λ^n_0` of the edge {0,1}, as a map `Δ[1] ⟶ Λ[n, 0]`. -/
def edge01 (n : ℕ) (hn : 3 ≤ n) : Δ[1] ⟶ (Λ[n, 0] : SSet.{u}) :=
  yonedaEquiv.symm (horn.edge₃ n 0 0 ⟨1, by omega⟩ (Fin.zero_le _) hn)

/-- The map `Δ^{0,1} → Δ^0` (the unique map to the terminal simplicial set). -/
def toPoint : Δ[1] ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _

/-- The source `Λ^n_0 ⊔_{Δ^{0,1}} Δ^0` of the type (C) map. -/
noncomputable def Src (n : ℕ) (hn : 3 ≤ n) : SSet.{u} :=
  pushout (edge01.{u} n hn) toPoint

/-- The target `Δ^n ⊔_{Δ^{0,1}} Δ^0` of the type (C) map. -/
noncomputable def Tgt (n : ℕ) (hn : 3 ≤ n) : SSet.{u} :=
  pushout (edge01.{u} n hn ≫ Λ[n, 0].ι) toPoint

/-- The type (C) map `Λ^n_0 ⊔_{Δ^{0,1}} Δ^0 ⟶ Δ^n ⊔_{Δ^{0,1}} Δ^0` induced by `Λ[n, 0].ι`. -/
noncomputable def incl (n : ℕ) (hn : 3 ≤ n) : Src.{u} n hn ⟶ Tgt.{u} n hn :=
  pushout.map _ _ _ _ Λ[n, 0].ι (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The set T of the target: all degenerate 2-simplices of `Δ^n ⊔_{Δ^{0,1}} Δ^0` together with
the image of the simplex `Δ^{0,1,n}` under `Δ^n ⟶ Δ^n ⊔_{Δ^{0,1}} Δ^0`. -/
noncomputable def thinT (n : ℕ) (hn : 3 ≤ n) : Set ((Tgt.{u} n hn) _⦋2⦌) :=
  (Tgt.{u} n hn).degenerate 2 ∪
    {(pushout.inl (edge01.{u} n hn ≫ Λ[n, 0].ι) toPoint).app (op ⦋2⦌)
      (stdSimplex.triangle 0 ⟨1, by omega⟩ (Fin.last n) (Fin.zero_le _) (Fin.le_last _))}

/-- The scaling of the source: the 2-simplices of `Λ^n_0 ⊔_{Δ^{0,1}} Δ^0` that lie in T. -/
noncomputable def thinTSrc (n : ℕ) (hn : 3 ≤ n) : Set ((Src.{u} n hn) _⦋2⦌) :=
  (incl.{u} n hn).app (op ⦋2⦌) ⁻¹' thinT.{u} n hn

/-- Every Kerodon infinity-bicategory `C`, scaled by its thin 2-simplices, has the extension
property for the generating scaled anodyne maps of type (C) of Lurie (Definition 3.1.3): for
every `n ≥ 3`, every map of scaled simplicial sets `(Λ^n_0 ⊔_{Δ^{0,1}} Δ^0, T) ⟶ C` extends along
the inclusion into `(Δ^n ⊔_{Δ^{0,1}} Δ^0, T)` to a map of scaled simplicial sets. -/
theorem main : ∀ (C : SSet.{u}), IsInftyBicategory C →
    ∀ (n : ℕ) (hn : 3 ≤ n) (f : Src.{u} n hn ⟶ C),
      (∀ τ ∈ thinTSrc n hn, IsThinSimplex C (f.app (op ⦋2⦌) τ)) →
      ∃ g : Tgt.{u} n hn ⟶ C,
        (∀ τ ∈ thinT n hn, IsThinSimplex C (g.app (op ⦋2⦌) τ)) ∧ incl n hn ≫ g = f := by
  sorry

end OMA.S_mo_461820

import Mathlib

/-!
# T-duality between positroid dissections of the hypersimplex and of the m = 2 amplituhedron

Source: https://arxiv.org/abs/2002.06164, Conjecture 6.9 (label `conj:dis`), dissection case,
with Definitions 2.2-2.9, 5.1 and 12.2 (Tomasz Łukowski, Matteo Parisi and Lauren K. Williams,
The positive tropical Grassmannian, the hypersimplex, and the m=2 amplituhedron)

Credit: @yhay81

Conjecture 6.9, dissection case: a collection of positroid polytopes `{Γ_π}` is a positroid
dissection of the hypersimplex `Δ_{k+1,n}` if and only if for all `Z ∈ Mat^{>0}_{n,k+2}` the
collection of T-dual Grasstopes `{Z_π̂}` is a positroid dissection of the amplituhedron
`A_{n,k,2}(Z)`.

Definitions of the source.
* `Gr^{≥0}_{k,n}` is the set of `V ∈ Gr_{k,n}` with all Plücker coordinates `p_I(V) ≥ 0`. The
  cell `S_π` of a decorated permutation `π` (Definition 12.2) is the set of `V` whose decorated
  permutation is `π`: for a matrix representing `V` with columns `c_1, ..., c_n`, `π(i)` is the
  first `j` (cyclically after `i`) with `c_i ∈ span{c_{i+1}, ..., c_j}`, and `i` is a loop if
  `c_i = 0`, a coloop if `c_i` is not in the span of the other columns.
* The moment map is `μ(A) = ∑_I |p_I(A)|^2 e_I / ∑_I |p_I(A)|^2`, `Γ°_π = μ(S_π)` and `Γ_π` is the
  closure of `Γ°_π`; `Δ_{k,n}` is the convex hull of the indicator vectors `e_I`, `|I| = k`.
  A positroid dissection of `Δ_{k,n}` (Definition 2.5) is a collection of cells with
  `dim Γ_π = n - 1` for each, `Γ°_π` and `Γ°_π'` disjoint for distinct cells, and
  `⋃ Γ_π = Δ_{k,n}`.
* For an `n × (k + 2)` matrix `Z` with all maximal minors positive, `Z̃(C) = C Z` (a point of
  `Gr_{k,k+2}`), `A_{n,k,2}(Z) = Z̃(Gr^{≥0}_{k,n})`, `Z°_π = Z̃(S_π)` and the Grasstope `Z_π` is the
  closure of `Z°_π`. A positroid dissection of `A_{n,k,2}(Z)` (Definition 2.9, `m = 2`) is a
  collection of cells with `dim Z_π = 2k` for each, `Z°_π` and `Z°_π'` disjoint for distinct
  cells, and `⋃ Z_π = A_{n,k,2}(Z)`.
* T-duality (Definition 5.1): a loopless `π = (a_1, ..., a_n)` (list notation) goes to
  `π̂ = (a_n, a_1, ..., a_{n-1})`, that is `π̂(i) = π(i - 1)`, every fixed point of `π̂` being a
  loop. By Lemma 5.2 this is a bijection from the loopless cells of `Gr^{≥0}_{k+1,n}` to the
  coloopless cells of `Gr^{≥0}_{k,n}`.

Encoding.
* Every fixed point of a loopless decorated permutation is a coloop, and every fixed point of a
  coloopless one is a loop, so both are plain permutations of `Fin n` (position `i + 1` of the
  paper is `i`). The anti-excedances of a loopless `σ` are `{i | σ i ≤ i}` (`aeLoopless`), those
  of a coloopless one `{i | σ i < i}` (`aeColoopless`), and `hat σ = σ * (finRotate n)⁻¹` is `π̂`.
* A point of `Gr^{≥0}_{k,n}` is represented by the `k × n` real matrices of rank `k` with all
  maximal minors `≥ 0` (`TNN`). The moment map, the map `Z̃` and the decorated permutation do not
  depend on the representative, so the images of a cell are the images of its set of matrices.
  The decorated permutation of `A` sends `i` to `i + gap A i` mod `n`, where `gap A i` is the
  least `d` such that column `i` lies in the span of the columns `i + 1, ..., i + d`; so
  `gap A i = 0` for a loop and `gap A i = n` for a coloop.
* `Gr_{k,k+2}` carries its usual topology, the quotient topology from the full-rank matrices.
  `dim Z_π = 2k` (full dimension in the `2k`-dimensional manifold `Gr_{k,k+2}`) is stated as `Z_π`
  having nonempty interior, which is equivalent for the closed semialgebraic set `Z_π`. The
  dimension of the convex polytope `Γ_π` is that of its affine span.
* The collection `{Γ_π}` is a finite set `C` of permutations with `aeLoopless σ = k + 1`, the
  loopless cells of `Gr^{≥0}_{k+1,n}`, and the T-dual collection is `C.image hat`. Distinct cells
  have distinct polytopes (the vertices of `Γ_π` are the `e_I` with `p_I ≠ 0` on `S_π`), so this
  is the same as a collection of positroid polytopes. `k + 2 ≤ n` makes `Mat^{>0}_{n,k+2}`
  nonempty.

Correction. The previously merged main was Lemma 5.2 (label `lem:hat`), that `hat` lowers the
number of anti-excedances by one and is a bijection from loopless to coloopless permutations: a
lemma proved in a few lines in the paper, which only makes T-duality well defined on cells. The
problem asks whether positroid dissections of `Δ_{k+1,n}` and of `A_{n,k,2}(Z)` correspond under
T-duality, which is the dissection case of Conjecture 6.9, so main now states that conjecture.
`hat`, `aeLoopless` and `aeColoopless` are unchanged; the cells, the moment map, the amplituhedron
map and the two notions of dissection are added.

Not stated: the tiling case of Conjecture 6.9 (proved later by Parisi, Sherman-Bennett and
Williams, arXiv 2104.08254) and the good-dissection and regular-subdivision variants
(Conjectures 8.9 and 10.7).
-/

namespace OMA.S_arxiv_2002_06164

/-- The T-duality map `π̂(i) = π(i - 1)`, on permutations of `Fin n`. -/
def hat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ * (finRotate n)⁻¹

/-- The number of anti-excedances of a loopless decorated permutation (fixed points are
coloops). -/
def aeLoopless {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i ≤ i).card

/-- The number of anti-excedances of a coloopless decorated permutation (fixed points are
loops). -/
def aeColoopless {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i < i).card

/-- The maximal minor `p_I(A)` of a `k × n` matrix `A` on the columns
`I = {s 0 < s 1 < ... < s (k - 1)}`. -/
noncomputable def minor {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (s : Fin k → Fin n) : ℝ :=
  (A.submatrix id s).det

/-- The `k`-element subsets `I` of `[n]`, as the strictly increasing maps `Fin k → Fin n`. -/
noncomputable def kSubsets (k n : ℕ) : Finset (Fin k → Fin n) := by
  classical exact Finset.univ.filter fun s => StrictMono s

/-- The `k × n` real matrices of rank `k` with all maximal minors nonnegative: the matrices
representing (by their row space) the points of `Gr^{≥0}_{k,n}`. -/
def TNN (k n : ℕ) : Set (Matrix (Fin k) (Fin n) ℝ) :=
  {A | A.rank = k ∧ ∀ s : Fin k → Fin n, StrictMono s → 0 ≤ minor A s}

/-- Column `i` of `A` lies in the span of the columns `i + 1, ..., i + d` (indices mod `n`; for
`d = 0` this span is `0`). -/
def InSpanNext {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) (d : ℕ) : Prop :=
  A.col i ∈ Submodule.span ℝ ((fun t : ℕ => A.col ((finRotate n ^ t) i)) '' Set.Icc 1 d)

/-- The least `d` with `InSpanNext A i d` (`d = n` always works). The decorated permutation of `A`
(Definition 12.2) sends `i` to `i + gap A i` mod `n`; `i` is a loop if `gap A i = 0` and a coloop
if `gap A i = n`. -/
noncomputable def gap {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) : ℕ :=
  sInf {d | InSpanNext A i d}

/-- The positroid cell `S_σ` of `Gr^{≥0}_{k,n}` of the loopless decorated permutation `σ` (fixed
points are coloops), as its set of representing matrices: the decorated permutation of `A` is
`σ`. -/
def cellLoopless {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Matrix (Fin k) (Fin n) ℝ) :=
  {A | A ∈ TNN k n ∧ ∀ i, gap A i = if σ i = i then n else ((σ i - i : Fin n) : ℕ)}

/-- The positroid cell `S_τ` of `Gr^{≥0}_{k,n}` of the coloopless decorated permutation `τ` (fixed
points are loops), as its set of representing matrices. -/
def cellColoopless {n : ℕ} (k : ℕ) (τ : Equiv.Perm (Fin n)) : Set (Matrix (Fin k) (Fin n) ℝ) :=
  {A | A ∈ TNN k n ∧ ∀ i, gap A i = ((τ i - i : Fin n) : ℕ)}

/-- The moment map `μ(A) = ∑_I p_I(A)^2 e_I / ∑_I p_I(A)^2` (Definition 2.3). -/
noncomputable def moment {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Fin n → ℝ :=
  (∑ s ∈ kSubsets k n, minor A s ^ 2)⁻¹ •
    ∑ s ∈ kSubsets k n, minor A s ^ 2 • (Set.range s).indicator (fun _ => (1 : ℝ))

/-- The hypersimplex `Δ_{k,n}`: the convex hull of the indicator vectors `e_I`, `|I| = k`. -/
def hypersimplex (k n : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ I : Finset (Fin n), I.card = k ∧ x = (I : Set (Fin n)).indicator (fun _ => 1)}

/-- `Γ°_σ = μ(S_σ)` for the loopless cell `S_σ` of `Gr^{≥0}_{k,n}` (Definition 2.4). -/
def openPolytope {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  moment '' cellLoopless k σ

/-- The positroid polytope `Γ_σ`, the closure of `μ(S_σ)` (Definition 2.4). -/
def polytope {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  closure (openPolytope k σ)

/-- Definition 2.5: the loopless cells `S_σ`, `σ ∈ C`, of `Gr^{≥0}_{k,n}` form a positroid
dissection of `Δ_{k,n}`. -/
def IsHypersimplexDissection (k n : ℕ) (C : Finset (Equiv.Perm (Fin n))) : Prop :=
  (∀ σ ∈ C, Module.finrank ℝ (affineSpan ℝ (polytope k σ)).direction = n - 1) ∧
  (∀ σ ∈ C, ∀ σ' ∈ C, σ ≠ σ' → Disjoint (openPolytope k σ) (openPolytope k σ')) ∧
  (⋃ σ ∈ C, polytope k σ) = hypersimplex k n

/-- The real Grassmannian `Gr_{k,N}` of `k`-dimensional subspaces of `ℝ^N`. -/
structure Gr (k N : ℕ) where
  /-- The subspace. -/
  space : Submodule ℝ (Fin N → ℝ)
  /-- It has dimension `k`. -/
  finrank_eq : Module.finrank ℝ space = k

/-- The row space of a full-rank `k × N` matrix, as a point of `Gr_{k,N}`. -/
def rowSpace {k N : ℕ} (B : {B : Matrix (Fin k) (Fin N) ℝ // B.rank = k}) : Gr k N :=
  ⟨Submodule.span ℝ (Set.range B.1.row), by rw [← Matrix.rank_eq_finrank_span_row]; exact B.2⟩

/-- The usual topology of `Gr_{k,N}`: the quotient topology from the full-rank matrices. -/
instance (k N : ℕ) : TopologicalSpace (Gr k N) :=
  TopologicalSpace.coinduced rowSpace inferInstance

/-- `Z̃(S)`: the points `C Z` (row spaces) of `Gr_{k,k+2}` for `C ∈ S` (Definition 2.7, `m = 2`). -/
def ampImage {k n : ℕ} (Z : Matrix (Fin n) (Fin (k + 2)) ℝ) (S : Set (Matrix (Fin k) (Fin n) ℝ)) :
    Set (Gr k (k + 2)) :=
  {W | ∃ C ∈ S, W.space = Submodule.span ℝ (Set.range (C * Z).row)}

/-- The amplituhedron `A_{n,k,2}(Z) = Z̃(Gr^{≥0}_{k,n})`. -/
def amplituhedron {k n : ℕ} (Z : Matrix (Fin n) (Fin (k + 2)) ℝ) : Set (Gr k (k + 2)) :=
  ampImage Z (TNN k n)

/-- The open Grasstope `Z°_τ = Z̃(S_τ)` of the coloopless cell `S_τ` of `Gr^{≥0}_{k,n}`
(Definition 2.8). -/
def openGrasstope {k n : ℕ} (Z : Matrix (Fin n) (Fin (k + 2)) ℝ) (τ : Equiv.Perm (Fin n)) :
    Set (Gr k (k + 2)) :=
  ampImage Z (cellColoopless k τ)

/-- The Grasstope `Z_τ`, the closure of `Z̃(S_τ)` in `Gr_{k,k+2}` (Definition 2.8). -/
def grasstope {k n : ℕ} (Z : Matrix (Fin n) (Fin (k + 2)) ℝ) (τ : Equiv.Perm (Fin n)) :
    Set (Gr k (k + 2)) :=
  closure (openGrasstope Z τ)

/-- Definition 2.9 with `m = 2`: the Grasstopes of the coloopless cells `S_τ`, `τ ∈ D`, of
`Gr^{≥0}_{k,n}` form a positroid dissection of `A_{n,k,2}(Z)`; `dim Z_τ = 2k` is stated as
nonempty interior in `Gr_{k,k+2}`. -/
def IsAmplituhedronDissection {k n : ℕ} (Z : Matrix (Fin n) (Fin (k + 2)) ℝ)
    (D : Finset (Equiv.Perm (Fin n))) : Prop :=
  (∀ τ ∈ D, (interior (grasstope Z τ)).Nonempty) ∧
  (∀ τ ∈ D, ∀ τ' ∈ D, τ ≠ τ' → Disjoint (openGrasstope Z τ) (openGrasstope Z τ')) ∧
  (⋃ τ ∈ D, grasstope Z τ) = amplituhedron Z

/-- Conjecture 6.9, dissection case: the loopless cells `S_σ`, `σ ∈ C`, of `Gr^{≥0}_{k+1,n}` give
a positroid dissection of `Δ_{k+1,n}` if and only if for every `Z ∈ Mat^{>0}_{n,k+2}` the T-dual
Grasstopes `Z_{hat σ}` give a positroid dissection of `A_{n,k,2}(Z)`. -/
theorem main : ∀ n k : ℕ, k + 2 ≤ n → ∀ C : Finset (Equiv.Perm (Fin n)),
    (∀ σ ∈ C, aeLoopless σ = k + 1) →
    (IsHypersimplexDissection (k + 1) n C ↔
      ∀ Z : Matrix (Fin n) (Fin (k + 2)) ℝ,
        (∀ s : Fin (k + 2) → Fin n, StrictMono s → 0 < (Z.submatrix s id).det) →
        IsAmplituhedronDissection Z (C.image hat)) := by
  sorry

end OMA.S_arxiv_2002_06164

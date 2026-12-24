import Mathlib

namespace OMA.S_arxiv_1806_05168

/-- A braid word on k+1 strands. The letter (i, b) is a crossing of the strands in
positions i and i+1 (counted from 0); it is a positive crossing, for the orientation in
which every strand runs upward, if b is true and a negative crossing if b is false.
By Alexander's theorem every oriented link is the closure of such a word, and Khovanov
homology and the pages E_r (r ≥ 1) of the Turner spectral sequence are link invariants,
so stating the conjecture for closed braid diagrams loses nothing. -/
abbrev BraidWord (k : ℕ) := List (Fin k × Bool)

variable {k : ℕ} (w : BraidWord k)

/-- Points of the closed braid diagram of w: a level 0, ..., N between the crossings
(N is the number of crossings; crossing t sits between levels t and t+1) and a strand
position 0, ..., k. The closure arcs glue level N to level 0. -/
abbrev Node := Fin (w.length + 1) × Fin (k + 1)

/-- A Kauffman state: at each crossing the 0-smoothing (false, positive marker) or the
1-smoothing (true, negative marker). -/
abbrev Res := Fin w.length → Bool

/-- Crossing t is smoothed horizontally (a cap and a cup) in v. The 0-smoothing of a
positive crossing and the 1-smoothing of a negative crossing are the oriented (vertical)
smoothings, as in Khovanov's convention, so the oriented resolution has homological
degree 0. -/
def horiz (v : Res w) (t : Fin w.length) : Bool := v t == (w.get t).2

/-- The arcs of the resolution of the diagram by v: closure arcs from level N to level 0,
vertical arcs through crossing t for the strands not involved in it, and at crossing t
either two vertical arcs or a cap and a cup. -/
def arc (v : Res w) (a b : Node w) : Prop :=
  (a.1 = Fin.last w.length ∧ b.1 = 0 ∧ a.2 = b.2) ∨
  ∃ t : Fin w.length,
    (a.1 = t.castSucc ∧ b.1 = t.succ ∧ a.2 = b.2 ∧
      (horiz w v t = false ∨ (a.2 ≠ (w.get t).1.castSucc ∧ a.2 ≠ (w.get t).1.succ))) ∨
    (horiz w v t = true ∧ a.1 = b.1 ∧ (a.1 = t.castSucc ∨ a.1 = t.succ) ∧
      a.2 = (w.get t).1.castSucc ∧ b.2 = (w.get t).1.succ)

instance (v : Res w) : DecidableRel (arc w v) := by
  intro a b; unfold arc; infer_instance

/-- The graph of the resolved diagram; its connected components are the circles of the
resolution. -/
def resGraph (v : Res w) : SimpleGraph (Node w) := SimpleGraph.fromRel (arc w v)

instance (v : Res w) : DecidableRel (resGraph w v).Adj := by
  unfold resGraph; infer_instance

/-- Two points lie on the same circle of the resolution v. -/
def SameCircle (v : Res w) (a b : Node w) : Prop := (resGraph w v).Reachable a b

instance (v : Res w) : DecidableRel (SameCircle w v) := by
  unfold SameCircle; infer_instance

/-- Enhanced states, the standard basis of the Khovanov complex: a Kauffman state v and a
label on each circle of v, true for 1 and false for X, recorded as a labelling of the
points that is constant along the arcs. -/
def EState := {s : Res w × (Node w → Bool) // ∀ a b, arc w s.1 a b → s.2 a = s.2 b}

instance : Fintype (EState w) := by unfold EState; infer_instance
instance : DecidableEq (EState w) := by unfold EState; infer_instance

/-- The circle of the resolution v through the point a, as a set of points. -/
def circleOf (v : Res w) (a : Node w) : Finset (Node w) :=
  Finset.univ.filter (fun b => SameCircle w v a b)

/-- The number of circles of v whose label under f is lab. -/
def numCircles (v : Res w) (f : Node w → Bool) (lab : Bool) : ℕ :=
  ((Finset.univ.filter (fun a => f a = lab)).image (circleOf w v)).card

/-- The quantum grading of an enhanced state, up to the additive constant
n_+ - 2 n_- that does not depend on the state: the number of circles labelled 1, minus the
number labelled X, plus the number of 1-smoothings. -/
def qdeg (s : EState w) : ℤ :=
  (numCircles w s.1.1 s.1.2 true : ℤ) - numCircles w s.1.1 s.1.2 false +
    (Finset.univ.filter (fun t => s.1.1 t = true)).card

/-- A point on the arc of crossing t that starts at the lower left corner. -/
def pL (t : Fin w.length) : Node w := (t.castSucc, (w.get t).1.castSucc)

/-- A point on the other arc of crossing t (through the upper right corner). Every circle
through crossing t passes through pL t or pR t. -/
def pR (t : Fin w.length) : Node w := (t.succ, (w.get t).1.succ)

/-- s' is obtained from s by changing the smoothing at crossing t from 0 to 1, and the
labels of s and s' agree on every circle that does not pass through crossing t. -/
def Adjacent (s s' : EState w) (t : Fin w.length) : Prop :=
  s.1.1 t = false ∧ s'.1.1 = Function.update s.1.1 t true ∧
  ∀ a, ¬ SameCircle w s.1.1 a (pL w t) → ¬ SameCircle w s.1.1 a (pR w t) → s.1.2 a = s'.1.2 a

instance (s s' : EState w) (t : Fin w.length) : Decidable (Adjacent w s s' t) := by
  unfold Adjacent; infer_instance

/-- Coefficient of c in m(a ⊗ b): m(1 ⊗ 1) = 1, m(1 ⊗ X) = m(X ⊗ 1) = X, m(X ⊗ X) = 0. -/
def mCoeff (a b c : Bool) : Bool := (a || b) && (c == (a && b))

/-- Coefficient of b ⊗ c in Δ(a): Δ(1) = 1 ⊗ X + X ⊗ 1, Δ(X) = X ⊗ X. -/
def comCoeff (a b c : Bool) : Bool := if a then b != c else (!b && !c)

/-- Coefficient of c in Turner's m_T(a ⊗ b): m_T(X ⊗ X) = X, all other products are 0. -/
def mTCoeff (a b c : Bool) : Bool := !a && !b && !c

/-- Coefficient of b ⊗ c in Turner's Δ_T(a): Δ_T(1) = 1 ⊗ 1, Δ_T(X) = 0. -/
def comTCoeff (a b c : Bool) : Bool := a && b && c

/-- The local coefficient at crossing t for a multiplication rule mc and a
comultiplication rule cc: if pL t and pR t lie on one circle of s, that circle splits;
otherwise the two circles through them merge. -/
def localCoeff (mc cc : Bool → Bool → Bool → Bool) (s s' : EState w) (t : Fin w.length) :
    Bool :=
  if SameCircle w s.1.1 (pL w t) (pR w t) then
    cc (s.1.2 (pL w t)) (s'.1.2 (pL w t)) (s'.1.2 (pR w t))
  else
    mc (s.1.2 (pL w t)) (s.1.2 (pR w t)) (s'.1.2 (pL w t))

/-- The matrix of Khovanov's differential over the integers (entry s' s is the
coefficient of s' in d s), with the standard sign (-1)^(number of 1-smoothings before
crossing t). -/
def khMatrix : Matrix (EState w) (EState w) ℤ := fun s' s =>
  ∑ t : Fin w.length,
    if Adjacent w s s' t ∧ localCoeff w mCoeff comCoeff s s' t = true then
      (-1) ^ (Finset.univ.filter (fun u : Fin w.length => u < t ∧ s.1.1 u = true)).card
    else 0

/-- The matrix of Turner's differential d_T over Z_2. -/
def turnerMatrix : Matrix (EState w) (EState w) (ZMod 2) := fun s' s =>
  ∑ t : Fin w.length,
    if Adjacent w s s' t ∧ localCoeff w mTCoeff comTCoeff s s' t = true then 1 else 0

/-- The integral Khovanov differential d on C(D). -/
def khDiff : (EState w → ℤ) →ₗ[ℤ] (EState w → ℤ) := (khMatrix w).mulVecLin

/-- The total differential d + d_T on C_Z2(D), where d is Khovanov's differential reduced
mod 2. -/
def turnerTotal : (EState w → ZMod 2) →ₗ[ZMod 2] (EState w → ZMod 2) :=
  ((khMatrix w).map (Int.cast : ℤ → ZMod 2)).mulVecLin + (turnerMatrix w).mulVecLin

/-- The quantum filtration of C_Z2(D): F^p is spanned by the enhanced states of quantum
grading at least 2p. Khovanov's d preserves the grading and d_T raises it by 2, so
d + d_T preserves each F^p and d_T raises the filtration index by exactly 1. -/
def filt (p : ℤ) : Submodule (ZMod 2) (EState w → ZMod 2) :=
  Submodule.pi {s | qdeg w s < 2 * p} (fun _ => ⊥)

/-- Z_r^p of the spectral sequence of the filtered complex (C_Z2(D), d + d_T), as in the
Stacks Project, Sections 12.23 and 12.24 (Tag 012K), here not yet divided by F^(p+1). -/
def cyc (r : ℕ) (p : ℤ) : Submodule (ZMod 2) (EState w → ZMod 2) :=
  (filt w p ⊓ (filt w (p + r)).comap (turnerTotal w)) ⊔ filt w (p + 1)

/-- B_r^p of the same spectral sequence (Stacks Project, Tag 012K), not yet divided by
F^(p+1). -/
def bdry (r : ℕ) (p : ℤ) : Submodule (ZMod 2) (EState w → ZMod 2) :=
  (filt w p ⊓ (filt w (p - r + 1)).map (turnerTotal w)) ⊔ filt w (p + 1)

/-- The dimension of E_r^p = Z_r^p / B_r^p. -/
noncomputable def pageDimAt (r : ℕ) (p : ℤ) : ℕ :=
  Module.finrank (ZMod 2) (cyc w r p ⧸ (bdry w r p).comap (cyc w r p).subtype)

/-- The total dimension of the page E_r of the Turner spectral sequence. E_0 is C_Z2(D),
E_1 is Khovanov homology over Z_2 with d_1 = d_T*, and d_r has bidegree (1, 2r). The
quantum gradings of enhanced states lie in [-B, B] for the bound B used here, so no
filtration level outside the range of summation contributes. -/
noncomputable def pageDim (r : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc (-((Fintype.card (Node w) : ℤ) + w.length))
      ((Fintype.card (Node w) : ℤ) + w.length), pageDimAt w r p

/-- The Turner spectral sequence collapses at the r-th page: all later pages have the
same total dimension as E_r, that is, d_s = 0 for every s ≥ r. -/
def TurnerCollapsesAt (r : ℕ) : Prop := ∀ s, r ≤ s → pageDim w s = pageDim w r

/-- Integral Khovanov homology H(L) has no element of order 2^j for any j ≥ r: whenever
2^r times a cycle is a boundary, already 2^(r-1) times it is a boundary. By Corollary
3.1.C of the source this says that the Bockstein spectral sequence collapses at the r-th
page. -/
def NoTwoPowerTorsionFrom (r : ℕ) : Prop :=
  ∀ z : EState w → ℤ, khDiff w z = 0 → (2 : ℤ) ^ r • z ∈ LinearMap.range (khDiff w) →
    (2 : ℤ) ^ (r - 1) • z ∈ LinearMap.range (khDiff w)

/-- Shumakovitch, Conjecture 3 (arXiv 1806.05168, Section 3.2): for every link L, here the
closure of a braid word w, and every r ≥ 1, if the Turner spectral sequence on H_Z2(L)
collapses at the r-th page, then the Bockstein spectral sequence collapses at the r-th
page as well, that is, H(L) has no torsion elements of order 2^j for j ≥ r. The second
sentence of the conjecture (links whose Z_2 homology lies on r adjacent diagonals) is
offered there as a special case and is not stated separately.

Correction: the previous version stated an abstract cocycle form of Lemma 3.2.A, the
relation between the Bockstein and Turner differentials, which the source proves and the
site lists as known, so it did not state the open question; it is replaced by Conjecture
3, the source's precise form of the conjectured relation between the two spectral
sequences, stated for the actual Khovanov complexes of closed braid diagrams. -/
theorem main : ∀ (k : ℕ) (w : BraidWord k) (r : ℕ), 1 ≤ r →
    TurnerCollapsesAt w r → NoTwoPowerTorsionFrom w r := by
  sorry

end OMA.S_arxiv_1806_05168

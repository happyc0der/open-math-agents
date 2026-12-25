import Mathlib

/-!
# Is planar minimum-dilation triangulation NP-hard?

Source: https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html
Credit: @happyc0der

## The question (community proposal, quoted)

The input consists of a finite set `P` of at least three points in the Euclidean plane, not all
on one line, given by rational coordinates, and a rational threshold `t > 1`. A triangulation `T`
is a straight-line triangulation of the convex hull with vertex set exactly `P`. Each edge is
weighted by its Euclidean length. Is it NP-hard to decide whether there exists such a
triangulation `T` in which, for every pair of distinct points `p, q` of `P`, the shortest `p`–`q`
path in `T` has length at most `t` times the Euclidean distance from `p` to `q`?

Background. Giannopoulos, Klein, Knauer, Kutz and Marx (Computing geometric minimum-dilation
graphs is NP-hard, IJCGA 20 (2010), Section 4) ask: in view of the result of Mulzer and Rote on
the minimum weight triangulation, is it also NP-hard to construct the minimum dilation
triangulation of a given point set? In their introduction they add that this is suggested by
the earlier hardness results (which impose an edge budget, or ask for a tree, a path or a
cycle) but not implied by them. It is a triangulation case of Open Problem 10 of Narasimhan and
Smid, Geometric Spanner Networks (companion list at the source URL). That list summarizes one
GKKKM theorem as hardness of deciding whether some plane graph on the points has stretch factor at
most `t`, without mentioning the edge budget that the theorem imposes; without the budget that
problem would coincide with this one (every plane graph extends to a triangulation, and adding
edges never increases dilation), so the summary should not be read as settling the question.
Fekete, Keldenich and Perk
(JoCG 17(2), 2026) report that the problem is not known to be NP-hard and that its complexity is
open.

## What `main` asserts

`main : NPHard` is the affirmative answer: the decision problem `MDTDec`, on valid instances, is
NP-hard under polynomial-time many-one reductions. A disproof of `main` answers no. (If P = NP
then every problem with a valid yes-instance and a valid no-instance is NP-hard, so a disproof
of `main` would in particular separate P from NP; this is inherent in the question as posed.)
Membership in NP is not asked.

## Modelling choices

* Points are `RatPt = ℚ × ℚ`; an instance is a list `S` of points (its order does not affect the
  answer) and a rational `t`. An instance is valid (`Valid`) when `S` has no repeated point, at
  least three points, is not contained in a line (Mathlib's `Collinear ℝ` of the embedded
  points), and `1 < t`. Only valid instances are inputs of the problem: every reduction must
  output valid instances. No general-position condition is imposed, as in the proposal.
* Triangulations (`IsTriangulation`): an edge-maximal plane straight-line graph on the points of
  `S`, as in the merged statement `e-mdt-complexity`. A graph on the indices of `S` is plane
  (`IsPSLG`) when no point of `S` lies in the open segment of an edge and distinct edges have
  disjoint open segments (Mathlib's `openSegment ℝ`); it is a triangulation when moreover no
  missing edge can be added. For a finite set of at least three points not all on one line these
  are exactly the straight-line triangulations of the convex hull with vertex set exactly the
  point set (Fekete, Keldenich and Perk define a triangulation as a maximal crossing-free graph
  on `P`); the open-segment conditions also handle points lying on a hull edge.
* Dilation (`HasDilationLe`): edges are weighted by Euclidean length (`euclid`, the square root
  of the sum of the squared coordinate differences), and the length of a walk is the sum of the
  lengths of its edges (`walkLen`). That the shortest `p`–`q` path has length at most
  `t * |pq|` is stated as: some walk from `p` to `q` has length at most `t * |pq|` (the graph
  is finite and lengths are nonnegative, so this is the same). It is required for every pair of
  distinct indices, that is, of distinct points.
* Complexity: decision problems are predicates on `List Bool`; polynomial time is Mathlib's
  `Turing.TM2ComputableInPolyTime` (multi-stack machines, steps bounded by a polynomial in the
  input length). `InNP` is the verifier definition, with polynomially bounded witnesses and the
  pair `(x, w)` encoded as `frame x ++ w`. `NPHard` quantifies over every NP language `L` and
  asks for a polynomial-time map `f` from bit strings to instances (the machine writes the
  binary code `encInstance (f x)`) with `f x` valid and `L x ↔ MDTDec (f x)` for every `x`.
  Turing (Cook) reductions are not counted.
* Encodings are binary and prefix-free, so sizes are bit lengths: a natural number by its binary
  digits in a self-delimiting frame, an integer by a sign bit and its absolute value, a rational
  by its normalized numerator and denominator, a list by self-delimited items. They are those of
  the merged statement `e-mdt-complexity`, which states `InP ∨ NPHard` for the same decision
  problem without the condition `1 < t`; the present statement asks only the NP-hardness
  question, as the proposal does, and adds the condition `1 < t` of the proposal.
-/

namespace OMA.S_minimum_dilation_triangulation_complexity

/-- A point in the plane with rational coordinates. -/
abbrev RatPt : Type := ℚ × ℚ

/-- Embedding of a rational point into `ℝ × ℝ` (used only for affine notions: segments and
collinearity). -/
def toR2 (p : RatPt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Euclidean distance between two rational points. -/
noncomputable def euclid (a b : RatPt) : ℝ :=
  Real.sqrt (((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2)

/-- The point list of an instance: no repeated point, at least three points, not all on one
line. -/
def ValidPoints (S : List RatPt) : Prop :=
  S.Nodup ∧ 3 ≤ S.length ∧ ¬ Collinear ℝ (Set.range (fun i : Fin S.length => toR2 (S.get i)))

/-- A plane straight-line graph on the points of `S` (vertices are the indices of `S`): no point
of `S` lies in the open segment of an edge, and distinct edges have disjoint open segments. -/
def IsPSLG (S : List RatPt) (G : SimpleGraph (Fin S.length)) : Prop :=
  (∀ i j k : Fin S.length, G.Adj i j → k ≠ i → k ≠ j →
    toR2 (S.get k) ∉ openSegment ℝ (toR2 (S.get i)) (toR2 (S.get j))) ∧
  (∀ i j u v : Fin S.length, G.Adj i j → G.Adj u v → s(i, j) ≠ s(u, v) →
    Disjoint (openSegment ℝ (toR2 (S.get i)) (toR2 (S.get j)))
             (openSegment ℝ (toR2 (S.get u)) (toR2 (S.get v))))

/-- A triangulation of `S`: an edge-maximal plane straight-line graph on the points of `S`. -/
def IsTriangulation (S : List RatPt) (G : SimpleGraph (Fin S.length)) : Prop :=
  IsPSLG S G ∧
  ∀ i j : Fin S.length, i ≠ j → ¬ G.Adj i j →
    ¬ IsPSLG S (G ⊔ SimpleGraph.fromEdgeSet {s(i, j)})

/-- Euclidean length of a walk: the sum of the Euclidean lengths of its edges. -/
noncomputable def walkLen {S : List RatPt} {G : SimpleGraph (Fin S.length)} :
    ∀ {u v : Fin S.length}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ rest => euclid (S.get u) (S.get v) + walkLen rest

/-- `G` has dilation at most `t`: every two distinct points are joined by a walk of length at
most `t` times their Euclidean distance. -/
def HasDilationLe (S : List RatPt) (G : SimpleGraph (Fin S.length)) (t : ℚ) : Prop :=
  ∀ i j : Fin S.length, i ≠ j →
    ∃ w : G.Walk i j, walkLen w ≤ (t : ℝ) * euclid (S.get i) (S.get j)

/-- The decision problem: the point set admits a triangulation of dilation at most `t`. -/
def MDTDec (p : List RatPt × ℚ) : Prop :=
  ValidPoints p.1 ∧
  ∃ G : SimpleGraph (Fin p.1.length), IsTriangulation p.1 G ∧ HasDilationLe p.1 G p.2

/-- A valid instance, as the proposal requires: a valid point list and a threshold `t > 1`. -/
def Valid (p : List RatPt × ℚ) : Prop :=
  ValidPoints p.1 ∧ 1 < p.2

/-- Prefix-free self-delimiting framing of a bit string. -/
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free binary code of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  frame ((Nat.digits 2 n).map (fun d => d == 1))

/-- Prefix-free binary code of an integer: a sign bit, then the absolute value. -/
def encInt (z : ℤ) : List Bool :=
  decide (0 ≤ z) :: encNat z.natAbs

/-- Prefix-free binary code of a rational number: normalized numerator, then denominator. -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Prefix-free binary code of a rational point. -/
def encPt (p : RatPt) : List Bool :=
  encRat p.1 ++ encRat p.2

/-- Prefix-free code of a list, given a prefix-free code of its items. -/
def encList {α : Type} (e : α → List Bool) (xs : List α) : List Bool :=
  xs.flatMap (fun x => true :: e x) ++ [false]

/-- Binary code of an instance `(S, t)`. -/
def encInstance (p : List RatPt × ℚ) : List Bool :=
  encList encPt p.1 ++ encRat p.2

/-- Binary code of a pair of bit strings (input and witness). -/
def encPair (p : List Bool × List Bool) : List Bool :=
  frame p.1 ++ p.2

/-- Binary code of a Boolean answer. -/
def encBool (b : Bool) : List Bool := [b]

/-- A language of bit strings is in NP: a polynomial-time verifier accepts some witness of
polynomially bounded length exactly for the strings of the language. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair encBool V) ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

/-- The minimum dilation triangulation problem (on valid instances) is NP-hard under
polynomial-time many-one reductions: every NP language reduces to it by a polynomial-time map
whose outputs are valid instances. -/
def NPHard : Prop :=
  ∀ L : List Bool → Prop, InNP L →
    ∃ f : List Bool → List RatPt × ℚ,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encInstance f) ∧
      ∀ x : List Bool, Valid (f x) ∧ (L x ↔ MDTDec (f x))

/-- Open problem (affirmative answer): deciding whether a set of at least three rational points
in the plane, not all on one line, admits a triangulation of dilation at most a rational
`t > 1` is NP-hard. -/
theorem main : NPHard := by
  sorry

end OMA.S_minimum_dilation_triangulation_complexity

import Mathlib

/-!
# Stellar moves on pairs of polyhedra

Source: https://mathoverflow.net/questions/251085 (asked by Joao Faria Martins, 30 September 2016)
Credit: @happyc0der

## The source

The question, quoted with the TeX removed:

  Let P and Q be polyhedra of ℝⁿ with Q ⊂ P. Let (M,N) and (M',N) be pairs of abstract
  simplicial complexes. Consider two triangulations f : (|M|,|N|) → (P,Q) and
  f : (|M'|,|N|) → (P,Q). By a triangulation we mean a homeomorphism f : |M| → P (|M| being the
  geometric realisation of M) which is linear (or more correctly affine) in each simplex of M and
  such that f sends |N| to Q. Suppose that the restrictions of f and f' to |N| coincide.
  Is this true? There exists a stellar subdivision S of N, inducing star subdivisions T and T'
  of M and M' and a sequence of abstract simplicial complexes
  (T,S) → (T_1,S) → (T_2,S) → … → (T_n,S) = (T',S),
  where T_i is obtained from T_{i-1} from a stellar subdivision, inverse stellar subdivision,
  both along simplices which do not belong to S, or a simplicial isomorphism which is the
  identity in S.

The asker adds that a proof can sort of be concocted from the proof of Alexander's result on
stellar moves in Glaser's book Geometrical Combinatorial Topology, Vol. 1, and that the relative
versions in Turaev and Viro (Topology 31 (1992)) and Casali (Geom. Dedicata 56 (1995)) seem to
miss the need to first break N by a stellar subdivision (a need that Glaser's book appears to
imply, and which the asker is not convinced cannot be removed). The question has no answers and
no comments.

## What `main` asserts

The affirmative answer, which is what the asker expects: for all data as above there are such
S, T, T' and such a sequence of moves. A disproof of `main` answers no.

## Modelling choices

* Complexes are Mathlib's `PreAbstractSimplicialComplex ℕ`: sets of nonempty finite sets of
  vertex labels (the faces), closed under nonempty subsets; `N ≤ M` says that N is a subcomplex
  of M. The vertices of K are the labels lying in some face of K. Labels in ℕ lose nothing for
  finite complexes (the finite vertex sets of M and M' can be relabelled into ℕ, keeping N), and
  the infinitely many unused labels supply the new vertices of stellar subdivisions.
* M and M' are assumed finite (`M.faces.Finite`, `M'.faces.Finite`; then N is finite too). The
  source does not say so, but Alexander's result on stellar moves is about finite complexes, and
  for infinite complexes the claim fails for a trivial reason: a move changes the vertex
  degrees at finitely many vertices only (and isomorphisms preserve degrees), so with N empty
  the triangulation of the plane by equilateral triangles is not related by finitely many moves
  to a triangulation of the plane with infinitely many vertices of degree 7. Finiteness also
  makes |M| compact.
* The geometric realisation |K| is the set of barycentric coordinate functions x : ℕ → ℝ
  supported on a face s of K (nonnegative, zero off s, summing to 1 over s), with the subspace
  topology of the product topology; for a finite complex this is the usual topology of the
  realisation. As sets of coordinate functions, |N| ⊆ |M| ∩ |M'|, so f and f' can be compared
  on |N|.
* A triangulation of P by K is a map f : (ℕ → ℝ) → ℝⁿ (only its values on |K| matter; ℝⁿ is
  `EuclideanSpace ℝ (Fin n)`) that is affine on every closed simplex, f x = ∑_{v ∈ s} x_v f(v)
  for x in the simplex of the face s (the vertex v is the point `Pi.single v 1`), whose
  restriction to |K| is a topological embedding, and with f(|K|) = P. So f is a homeomorphism
  |K| → P that is affine on each simplex. P and Q need no separate hypothesis of being
  polyhedra: f(|M|) and f(|N|) are polyhedra.
* f sends |N| to Q is read as f(|N|) = Q (a triangulation of the pair (P,Q)). Since f = f' on
  |N| and Q occurs nowhere else, reading it as f(|N|) ⊆ Q gives an equivalent statement.
* The source names both triangulations f; the second one is f'.
* The elementary stellar subdivision (starring) of K at a face σ with a new vertex a (a label in
  no face of K) is (σ,a)K = (K − st(σ,K)) ∪ a ∗ ∂σ ∗ lk(σ,K): the faces of K not containing σ,
  together with the faces a ∪ α ∪ β, where α is a proper (possibly empty) subset of σ and β is
  empty or in the link lk(σ,K), the set of faces β of K disjoint from σ with σ ∪ β a face of K.
  This is the combinatorial form of starring at a point inside σ; where the point lies plays
  no role (for a vertex σ = {v} the starring just renames v to a). A stellar subdivision is a
  finite sequence of starrings, possibly none.
* The stellar subdivision S of N induces T and T' by performing the same starrings (same faces,
  same new vertices) on M and M'. `JointStarring` is one such step on the triple (N, M, M'); the
  new vertex must be new for all three complexes, and the face starred must lie in the current
  subdivision of N.
* `RelMove S K L` is one move of the sequence: S is a subcomplex of K and of L (the pairs
  (T_i,S)), and either L is a starring of K at a face σ ∉ S (stellar subdivision), or K is a
  starring of L at a face σ ∉ S (inverse stellar subdivision), or L is the image `K.map e` of K
  under a permutation e of ℕ fixing every vertex of S (simplicial isomorphism that is the
  identity on S; every isomorphism between finite complexes labelled in ℕ extends to such a
  permutation).
  Asking for S ≤ L matters for inverse moves, which could otherwise delete a vertex of S.
* The sequence of moves is `Relation.ReflTransGen (RelMove S) T T'` (no moves when T = T').
  As in the source, the moves are combinatorial: the intermediate complexes carry no maps to P.

## Status

For N empty (then S = N is empty and the moves are unrestricted), `main` follows from
Alexander's result (Ann. of Math. 31 (1930)) that finite complexes with PL homeomorphic
realisations are related by finitely many stellar subdivisions, inverse stellar subdivisions and
simplicial isomorphisms. The relative form asked here is unanswered on MathOverflow.
-/

namespace OMA.S_mo_251085

/-- Abstract simplicial complexes with vertex labels in `ℕ` (finiteness is a hypothesis of
`main`). -/
abbrev Cx := PreAbstractSimplicialComplex ℕ

/-- The vertices of `K`: the labels lying in some face. -/
def vertices (K : Cx) : Set ℕ := {v | ∃ s ∈ K, v ∈ s}

/-- The closed geometric simplex of the face `s`, in barycentric coordinates `x : ℕ → ℝ`. -/
def geomSimplex (s : Finset ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ s → x v = 0) ∧ ∑ v ∈ s, x v = 1}

/-- The geometric realisation `|K|`: the union of the closed simplices of the faces of `K`. -/
def realization (K : Cx) : Set (ℕ → ℝ) :=
  ⋃ s ∈ K, geomSimplex s

/-- `f` is affine on every closed simplex of `K`: on the simplex of a face `s` it is the affine
combination of its values at the vertices `Pi.single v 1`, `v ∈ s`. -/
def IsSimplexwiseAffine {n : ℕ} (K : Cx) (f : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s ∈ K, ∀ x ∈ geomSimplex s, f x = ∑ v ∈ s, x v • f (Pi.single v 1)

/-- `f` triangulates `P` by `K`: it is affine on each simplex of `K` and restricts to a
homeomorphism from `|K|` onto `P`. -/
def IsTriangulation {n : ℕ} (K : Cx) (f : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n))
    (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSimplexwiseAffine K f ∧ Topology.IsEmbedding (fun x : realization K => f x) ∧
    f '' realization K = P

/-- The link of `σ` in `K`: the faces `β` of `K` disjoint from `σ` with `σ ∪ β` a face. -/
def link (K : Cx) (σ : Finset ℕ) : Set (Finset ℕ) :=
  {β | β ∈ K ∧ Disjoint σ β ∧ σ ∪ β ∈ K}

/-- The faces of the starring `(σ,a)K = (K − st(σ,K)) ∪ a ∗ ∂σ ∗ lk(σ,K)`: the faces of `K`
not containing `σ`, and the faces `a ∪ α ∪ β` with `α ⊂ σ` proper (possibly empty) and `β`
empty or in the link of `σ`. -/
def starFaces (K : Cx) (σ : Finset ℕ) (a : ℕ) : Set (Finset ℕ) :=
  {τ | τ ∈ K ∧ ¬ σ ⊆ τ} ∪
    {τ | ∃ α β : Finset ℕ, α ⊂ σ ∧ (β = ∅ ∨ β ∈ link K σ) ∧ τ = insert a (α ∪ β)}

/-- `L` is the elementary stellar subdivision of `K` at its face `σ`, with the new vertex `a`. -/
def IsStarring (K : Cx) (σ : Finset ℕ) (a : ℕ) (L : Cx) : Prop :=
  σ ∈ K ∧ a ∉ vertices K ∧ L.faces = starFaces K σ a

/-- One step of a stellar subdivision of `N` together with the subdivisions it induces on `M`
and `M'`: the same starring (same face, same new vertex) applied to the three components of a
triple `(N, M, M')`. -/
def JointStarring (X Y : Cx × Cx × Cx) : Prop :=
  ∃ σ a, IsStarring X.1 σ a Y.1 ∧ IsStarring X.2.1 σ a Y.2.1 ∧ IsStarring X.2.2 σ a Y.2.2

/-- One move relative to `S`, between complexes both containing `S`: a stellar subdivision or
an inverse stellar subdivision at a face not in `S`, or a simplicial isomorphism (a permutation
of the labels) that is the identity on the vertices of `S`. -/
def RelMove (S K L : Cx) : Prop :=
  S ≤ K ∧ S ≤ L ∧
    ((∃ σ a, σ ∉ S ∧ IsStarring K σ a L) ∨
      (∃ σ a, σ ∉ S ∧ IsStarring L σ a K) ∨
      (∃ e : ℕ ≃ ℕ, (∀ v ∈ vertices S, e v = v) ∧ L = K.map e))

/-- For finite triangulations `f` of `(P, Q)` by `(M, N)` and `f'` of `(P, Q)` by `(M', N)` that
agree on `|N|`, some stellar subdivision `S` of `N`, with the subdivisions `T` and `T'` it
induces on `M` and `M'`, admits a sequence of moves relative to `S` from `T` to `T'`. -/
theorem main :
    ∀ (n : ℕ) (P Q : Set (EuclideanSpace ℝ (Fin n))) (M M' N : Cx),
      M.faces.Finite → M'.faces.Finite → N ≤ M → N ≤ M' →
      ∀ f f' : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n),
        IsTriangulation M f P → IsTriangulation M' f' P →
        f '' realization N = Q → f' '' realization N = Q →
        (∀ x ∈ realization N, f x = f' x) →
        ∃ S T T' : Cx,
          Relation.ReflTransGen JointStarring (N, M, M') (S, T, T') ∧
          Relation.ReflTransGen (RelMove S) T T' := by
  sorry

end OMA.S_mo_251085

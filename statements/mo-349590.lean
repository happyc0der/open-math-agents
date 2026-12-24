import Mathlib

/-!
# Group homomorphisms between Eilenberg-MacLane spaces

Source: https://mathoverflow.net/questions/349590 (Bastiaan Cnossen, at.algebraic-topology)
Credit: @happyc0der

## The source claim

For discrete abelian groups G and H, based homotopy classes [K(G,n), K(H,n)]_* correspond
bijectively to Hom_Ab(G,H). The asker asks whether the same holds for homotopy classes of
group homomorphisms K(G,n) -> K(H,n), with K(G,n) modelled by McCord's G-linearization
G[S^n] = B(G,S^n): its elements are formal sums of terms g_i x_i with g_i in G and x_i in S^n,
with the expected identifications and topology, a topological abelian group under addition of
formal sums. The precise form asked:

  Question: Do we have a bijection pi_0(Hom_TopAb(G[S^n],H[S^n])) = Hom_Ab(G,H)?

The candidate maps: f is sent to pi_n(f), and phi : G -> H is sent to phi[S^n] : G[S^n] -> H[S^n];
clearly pi_n(phi[S^n]) = phi. In the asker's words, it is not so clear whether every continuous
group homomorphism f : G[S^n] -> H[S^n] is homotopic (through group homomorphisms) to one of the
form phi[S^n]. The asker sketches an argument for the yes answer (clear for finitely generated
G, with a doubtful passage to colimits) and asks whether it works.

## What main asserts

main asserts the YES answer: for every n >= 1 and all discrete abelian groups G and H, the
canonical map Hom_Ab(G,H) -> pi_0(Hom_TopAb(G[S^n],H[S^n])), phi |-> [phi[S^n]], is bijective.
Since pi_n(phi[S^n]) = phi, this says exactly that the two candidate maps are mutually inverse
bijections (bijectivity of the canonical map is read as the meaning of the question, not the
mere existence of some bijection of sets). A disproof of main (some n >= 1 and some G, H for
which the map is not bijective) answers NO.

## Modelling choices

* The group G[X] is `Lin G X x₀`, the quotient of `X →₀ G` (finitely supported functions,
  i.e. formal sums with g x + h x = (g + h) x and 0 x = 0) by the subgroup of sums supported
  at the basepoint (g x₀ = 0). It is isomorphic to McCord's B(G,X), the finitely supported
  u : X -> G with u(x₀) = 0. `Lin` is a def, so no quotient-group topology instance applies.
* Topology on G[X] (McCord): the final topology for the maps `sumMap x₀ k : (G × X)^k -> G[X]`,
  (g_i, x_i)_i |-> sum of g_i x_i, for all k, where (G × X)^k = `Fin k → G × X` has the product
  topology. A set is open for it iff its intersection with each filtration stage B_k(G,X) (sums
  of at most k terms, with the identification topology from (G × X)^k) is open there, which is
  McCord's weak topology. McCord works with compactly generated spaces; here G is discrete and
  X = S^n is compact Hausdorff, so each (G × X)^k is locally compact Hausdorff and the quotient
  of their disjoint union is already compactly generated: no k-ification changes anything.
* S^n is `Sph n`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, based at
  (1, 0, ..., 0) (`north n`). G and H carry the discrete topology. n >= 1 as for K(G,n);
  G and H range over all abelian groups in `Type` (not only finitely generated ones).
* phi[X] is `linCMap x₀ phi`, the sum of g_i x_i |-> the sum of phi(g_i) x_i (induced by
  `Finsupp.mapRange`), packaged with its continuity proof as a continuous homomorphism.
* Hom_TopAb(G[S^n], H[S^n]) is `ContinuousAddMonoidHom` (all continuous group homomorphisms),
  with Mathlib's topology on it: induced from the compact-open topology on continuous maps.
  pi_0 is Mathlib's `ZerothHomotopy` (path components). Because G[S^n] is a quotient of the
  locally compact Hausdorff space given by the disjoint union of the (G × S^n)^k, a path in
  this space between f and f' is the same as a continuous F : [0,1] × G[S^n] -> H[S^n] with
  F(0,-) = f, F(1,-) = f' and every F(t,-) additive, i.e. a homotopy through group
  homomorphisms, which is the asker's phrase; paths in the compactly generated mapping space
  are the same homotopies, so pi_0 agrees with the one in the asker's convenient category.
  Nothing requires G[S^n] to be a topological group for Mathlib's product topology.

Not stated: the asker's proposed proof strategy and the request for references.
-/

namespace OMA.S_mo_349590

noncomputable section

/-- McCord's `G[X] = B(G, X)` as an abelian group: formal sums of terms `g x` (`g : G`, `x : X`)
with `g x + h x = (g + h) x`, modulo the basepoint relation `g x₀ = 0`. -/
def Lin (G : Type*) [AddCommGroup G] (X : Type*) (x₀ : X) : Type _ :=
  (X →₀ G) ⧸ (Finsupp.singleAddHom x₀ : G →+ (X →₀ G)).range

instance (G : Type*) [AddCommGroup G] (X : Type*) (x₀ : X) : AddCommGroup (Lin G X x₀) :=
  inferInstanceAs (AddCommGroup ((X →₀ G) ⧸ (Finsupp.singleAddHom x₀ : G →+ (X →₀ G)).range))

/-- The formal-sum map `(G × X)^k → G[X]`, `(gᵢ, xᵢ)ᵢ ↦ ∑ gᵢ xᵢ`. -/
def sumMap {G : Type*} [AddCommGroup G] {X : Type*} (x₀ : X) (k : ℕ) (v : Fin k → G × X) :
    Lin G X x₀ :=
  QuotientAddGroup.mk (∑ i, Finsupp.single (v i).2 (v i).1)

/-- McCord's topology on `G[X]`: the final topology for all the maps `sumMap x₀ k`, `k : ℕ`,
i.e. the weak topology of the filtration by number of terms, each stage carrying the
identification topology from `(G × X)^k`. -/
instance {G : Type*} [AddCommGroup G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
    (x₀ : X) : TopologicalSpace (Lin G X x₀) :=
  ⨆ k : ℕ, TopologicalSpace.coinduced (sumMap x₀ k) inferInstance

/-- `φ[X] : G[X] →+ H[X]`, `∑ gᵢ xᵢ ↦ ∑ φ(gᵢ) xᵢ`. -/
def linMap {G H : Type*} [AddCommGroup G] [AddCommGroup H] {X : Type*} (x₀ : X) (φ : G →+ H) :
    Lin G X x₀ →+ Lin H X x₀ :=
  QuotientAddGroup.map _ _ (Finsupp.mapRange.addMonoidHom φ) (by
    rintro f ⟨g, rfl⟩
    exact ⟨φ g, by simp⟩)

/-- `φ[X]` as a continuous group homomorphism (`G` discrete, so every `φ` is continuous). -/
def linCMap {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H]
    {X : Type*} [TopologicalSpace X] (x₀ : X) (φ : G →+ H) :
    ContinuousAddMonoidHom (Lin G X x₀) (Lin H X x₀) where
  toAddMonoidHom := linMap x₀ φ
  continuous_toFun := by
    show Continuous (linMap x₀ φ)
    refine continuous_iSup_dom.2 fun k => ?_
    rw [continuous_coinduced_dom]
    have h : (linMap x₀ φ) ∘ sumMap x₀ k =
        sumMap x₀ k ∘ (fun v i => (φ (v i).1, (v i).2)) := by
      funext v
      show (QuotientAddGroup.mk (Finsupp.mapRange.addMonoidHom φ
          (∑ i, Finsupp.single (v i).2 (v i).1)) : (X →₀ H) ⧸ _) =
        QuotientAddGroup.mk (∑ i, Finsupp.single (v i).2 (φ (v i).1))
      congr 1
      simp [map_sum, Finsupp.mapRange_single]
    rw [h]
    refine (continuous_iSup_rng (i := k) continuous_coinduced_rng).comp ?_
    exact continuous_pi fun i =>
      ((continuous_of_discreteTopology (f := φ)).comp ((continuous_apply i).fst)).prodMk
        ((continuous_apply i).snd)

/-- The `n`-sphere: the unit sphere of `ℝ^(n+1)`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The basepoint `(1, 0, …, 0)` of `Sph n`. -/
def north (n : ℕ) : Sph n := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- MathOverflow 349590, YES direction: for `n ≥ 1` and discrete abelian groups `G`, `H`, the
canonical map `Hom_Ab(G, H) → π₀(Hom_TopAb(G[Sⁿ], H[Sⁿ]))`, `φ ↦ [φ[Sⁿ]]`, is a bijection.
Here `π₀` is `ZerothHomotopy` of the space of continuous group homomorphisms with its
compact-open topology, so two such maps have the same class iff they are homotopic through
continuous group homomorphisms. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H]
        [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H] [DiscreteTopology H],
        Function.Bijective
          (fun φ : G →+ H => ZerothHomotopy.mk (linCMap (north n) φ)) := by
  sorry

end

end OMA.S_mo_349590

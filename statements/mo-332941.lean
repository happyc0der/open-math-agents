import Mathlib

/-!
# Extending homomorphisms of semiabelian schemes over a normal base

Source: https://mathoverflow.net/questions/332941
Asked by user140765 (MathOverflow, 2019-05-31; CC BY-SA). Credit: @happyc0der

## The question

The asker recalls that in the Storrs volume (Cornell-Silverman, Arithmetic Geometry), Chapter 2
(Faltings), Lemma 1 states that if you have two semiabelian varieties over a normal scheme, then
a homomorphism defined over an open dense subset extends uniquely over the whole base. The proof
there uses phrases such as one reduces immediately and follows in a thousand other ways, without
references, and the asker asks for a detailed proof, with precise theorem numbers rather than a
bare pointer to EGA or SGA. The question has no answers and no comments.

## The lemma in the original paper

G. Faltings, Endlichkeitssätze für abelsche Varietäten über Zahlkörpern, Invent. Math. 73
(1983), 349-366, §2, p. 350 (Chapter 2 of the Storrs volume is its English translation):

* Definition. Sei S ein Schema (oder ein algebraic stack). Eine semiabelsche Varietät der
  relativen Dimension g über S ist eine glatte algebraische Gruppe p: G → S, so daß die Fasern
  von p zusammenhängend von der Dimension g sind, und Erweiterungen einer abelschen Varietät
  durch einen Torus. (A semiabelian variety of relative dimension g over S is a smooth algebraic
  group p : G → S whose fibres are connected of dimension g and are extensions of an abelian
  variety by a torus.)
* Lemma 1. Sei S normal, U ⊂ S offen und dicht, p₁: A₁ → S und p₂: A₂ → S zwei semiabelsche
  Varietäten, φ: A₁/U → A₂/U ein über U definierter Homomorphismus algebraischer Gruppen. Dann
  läßt sich φ eindeutig auf ganz S fortsetzen. (Let S be normal, U ⊂ S open and dense, A₁ and
  A₂ semiabelian varieties over S, and φ : A₁/U → A₂/U a homomorphism of algebraic groups over
  U. Then φ extends uniquely to all of S.)
* The proof begins: this is well known if S is the spectrum of a complete discrete valuation
  ring; in general one reduces immediately to S noetherian and excellent.

## What `main` states

For a Noetherian normal scheme `S`, a dense open subset `U` of `S`, and semiabelian schemes `G`
and `H` over `S`, every homomorphism `φU : G_U → H_U` of group schemes over `U` is the base
change to `U` of exactly one homomorphism `φ : G → H` of group schemes over `S`. This is
Faltings's Lemma 1 with the Noetherian hypothesis added (see below); `main` asserts it, and a
disproof of `main` would be a counterexample to the lemma over a Noetherian normal base.

## Modelling choices

* Group schemes over a scheme `X` are commutative group objects of `Over X` for its cartesian
  monoidal structure, given by fibre products over `X` (Mathlib's `CommGrp (Over X)`), as in the
  merged statement mo-164962; morphisms in `CommGrp (Over X)` are homomorphisms of group
  schemes over `X`. Faltings does not say commutative, but nothing is lost: over a reduced base
  (a normal one is reduced) a smooth group scheme with commutative fibres is commutative, since
  the commutator morphism and the constant unit morphism on the reduced scheme `G ×_S G` agree on
  every fibre, so their equalizer is a surjective immersion into a reduced scheme, hence an
  isomorphism.
* Base change to `U` is the functor induced on commutative group objects by pullback along the
  open immersion `U.ι : U → S` (`(Over.pullback U.ι).mapCommGrp`); the underlying scheme of
  `G_U` is `G ×_S U`. To extend `φU` means to give `φ : G ⟶ H` in `CommGrp (Over S)` whose base
  change is `φU`; `main` asserts existence and uniqueness of such `φ` (`∃!`). Dense means
  topologically dense (offen und dicht).
* Normal scheme (`IsNormalScheme`): every local ring `O_{S,x}` is an integrally closed domain
  (Stacks Tag 033H). Mathlib has no class for normal schemes.
* The Noetherian hypothesis `[IsNoetherian S]` is not in Faltings's statement, whose proof
  reduces to S noetherian and excellent. Without some finiteness hypothesis the lemma is false.
  Let `k` be a field and `R = ∏_{i ∈ ℕ} k`. Every local ring of `R` is a field (`R` is von
  Neumann regular), so `S = Spec R` is normal. For the `i`-th unit vector `e_i`, the open set
  `D(e_i)` is the single point `p_i = ker (R → k, a ↦ a_i)`, and the union `U` of these points
  is dense, since a nonempty basic open `D(f)` has `f_i ≠ 0` for some `i` and then contains
  `p_i`. As a scheme `U` is the disjoint union of the open subschemes `D(e_i) ≅ Spec k`. Take
  `G = H = G_m`. A homomorphism `G_m → G_m` over `Spec A` sends `t` to a group-like unit
  `Σ a_n t^n` of `A[t, t⁻¹]`, that is, the `a_n` are orthogonal idempotents with `Σ a_n = 1`.
  So homomorphisms over `U` are arbitrary integer sequences `(n_i)` (one exponent for each copy
  of `Spec k`), while homomorphisms over `S` are the functions `ℕ → ℤ` with finite image, because
  the idempotents of `R` are the indicator functions of subsets of `ℕ`. The homomorphism over
  `U` with `n_i = i` therefore does not extend. Faltings and Chai state the lemma for a normal
  Noetherian base (Degeneration of Abelian Varieties, 1990, Chapter I, Proposition 2.7; this
  attribution was not checked against the book). Excellence is not assumed. Assuming
  `IsLocallyNoetherian S` instead would give an equivalent statement: extensions are unique, so
  extensions over the Noetherian affine opens of `S` agree on overlaps and glue.
* Semiabelian scheme (`IsSemiabelian`): the structure morphism `G → S` is smooth and separated,
  and for every point `s` of `S` the fibre `G_s = G ×_S Spec κ(s)`, a commutative group scheme
  over the residue field `κ(s)`, is an extension of an abelian variety by a torus. This is
  Faltings's definition, with smooth algebraic group read as smooth separated commutative group
  scheme, the usual definition of a semiabelian scheme and the one in the restatement of this
  problem on Left to Solve. Further remarks:
  - The relative dimension is not fixed, for `G` and `H` separately. The relative dimension of a
    smooth group scheme is locally constant on `S`, and a Noetherian `S` is the disjoint union of
    finitely many open connected components, on each of which Faltings's lemma applies; so
    `main` is equivalent to the version with fixed relative dimensions. Connectedness of the
    fibres follows from the extension structure.
  - Quasi-compactness of `G → S` is not imposed. It is automatic for smooth group schemes with
    connected fibres: over an affine open `V` of `S`, a quasi-compact open neighbourhood `W` of
    the unit section of `G_V` satisfies `W · W = G_V`, since this holds on every fibre, which is
    irreducible.
  - Faltings asks the fibres over the residue fields to be extensions; the Left to Solve
    restatement says geometric fibres. The two agree: an extension stays an extension after base
    change to an algebraic closure `κ̄`, and conversely, if `G_s ×_{κ(s)} κ̄` is an extension of
    an abelian variety by a torus `T'`, then a maximal torus `T` of `G_s` defined over `κ(s)`
    (Grothendieck's theorem on maximal tori, SGA 3, Exp. XIV) satisfies `T_κ̄ = T'`, the unique
    maximal torus, and `G_s / T` is an abelian variety because its base change to `κ̄` is one.
* Torus over a field `K` (`IsTorus`): a commutative group scheme `T` over `K` whose base change
  to an algebraic closure `K̄` (Mathlib's `AlgebraicClosure K`) is isomorphic as a group scheme
  over `K̄` to the split torus `G_m^r` for some `r ≥ 0`. The rank `r = 0` (the trivial torus) is
  allowed, so abelian schemes are semiabelian, and the torus rank may vary with `s`.
* The split torus `splitTorus L r` is `Spec L[ℤ^r]` over `Spec L`, where
  `L[ℤ^r] = AddMonoidAlgebra L (Fin r → ℤ)` is the group algebra of `ℤ^r` (Laurent polynomials in
  `r` variables) with its Hopf algebra structure `t^g ↦ t^g ⊗ t^g`; the group scheme structure is
  Mathlib's `instCommGrpObjSpecAsOverSpec`. Its points in an `L`-algebra `A` are the group
  homomorphisms `ℤ^r → Aˣ`, that is `(Aˣ)^r`.
* Abelian variety over a field `K` (`IsAbelianVariety`): a group scheme over `K` whose structure
  morphism is proper and geometrically integral (Stacks Tag 03RO; the merged statement mo-164962
  uses the same definition); smoothness is automatic over a field. Dimension `0` is allowed (the
  trivial abelian variety), so tori are semiabelian.
* Extension (`IsExtensionOfAbelianVarietyByTorus`): homomorphisms `i : T → G` and `π : G → A`
  with `T` a torus, `A` an abelian variety, `π` flat and surjective, and the square formed by
  `i`, `T → Spec K`, `π` and the unit section of `A` a pullback in `Over (Spec K)`, so that `i`
  identifies `T` with the scheme-theoretic kernel `G ×_A Spec K` of `π`. Over a field, where `π`
  is then faithfully flat of finite presentation, this is exactness of `0 → T → G → A → 0` as
  fppf sheaves, the usual meaning of extension.
* All schemes are in one universe `u`.

## Status

A known theorem: Faltings 1983, with the proof sketch quoted above, and the version of Faltings
and Chai cited above. The MathOverflow question asks only for a detailed proof, so `main` is
stated in the affirmative.
-/

namespace OMA.S_mo_332941

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

/-- A normal scheme: every local ring `O_{S,x}` is an integrally closed domain. -/
def IsNormalScheme (S : Scheme.{u}) : Prop :=
  ∀ x : S, IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)

/-- Schemes over `Spec K`, with the cartesian monoidal structure given by fibre products over
`Spec K`. -/
abbrev SchemeOver (K : Type u) [CommRing K] := Over (Spec (CommRingCat.of K))

/-- The split torus `G_m^r` over a field `L`: `Spec` of the group algebra `L[ℤ^r]` (Laurent
polynomials in `r` variables) over `Spec L`, with the group law given by the comultiplication
`t^g ↦ t^g ⊗ t^g`. -/
noncomputable def splitTorus (L : Type u) [Field L] (r : ℕ) : CommGrp (SchemeOver L) :=
  CommGrp.mk ((Spec (CommRingCat.of (AddMonoidAlgebra L (Fin r → ℤ)))).asOver
    (Spec (CommRingCat.of L)))

/-- The morphism `Spec K̄ → Spec K` for an algebraic closure `K̄` of `K`. -/
noncomputable abbrev toAlgClosure (K : Type u) [Field K] :
    Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

/-- A torus over a field `K`: its base change to an algebraic closure of `K` is isomorphic, as a
group scheme, to a split torus `G_m^r` for some `r` (`r = 0` allowed). -/
def IsTorus {K : Type u} [Field K] (T : CommGrp (SchemeOver K)) : Prop :=
  ∃ r : ℕ, Nonempty ((Over.pullback (toAlgClosure K)).mapCommGrp.obj T ≅
    splitTorus (AlgebraicClosure K) r)

/-- An abelian variety over a field `K`: a group scheme over `K` whose structure morphism is
proper and geometrically integral. -/
def IsAbelianVariety {K : Type u} [Field K] (A : CommGrp (SchemeOver K)) : Prop :=
  IsProper A.X.hom ∧ GeometricallyIntegral A.X.hom

/-- A commutative group scheme `G` over a field `K` is an extension of an abelian variety by a
torus: there are a torus `T`, an abelian variety `A` and homomorphisms `i : T → G`, `π : G → A`
with `π` faithfully flat and `i` the kernel of `π` (the square formed by `i`, `T → Spec K`, `π`
and the unit section of `A` is a pullback). -/
def IsExtensionOfAbelianVarietyByTorus {K : Type u} [Field K] (G : CommGrp (SchemeOver K)) :
    Prop :=
  ∃ (T A : CommGrp (SchemeOver K)) (i : T ⟶ G) (π : G ⟶ A),
    IsTorus T ∧ IsAbelianVariety A ∧ Flat π.hom.hom.hom.left ∧ Surjective π.hom.hom.hom.left ∧
      IsPullback i.hom.hom.hom (toUnit T.X) π.hom.hom.hom η[A.X]

/-- A semiabelian scheme over `S`: a smooth separated commutative group scheme over `S` whose
fibre over every point `s`, a group scheme over the residue field `κ(s)`, is an extension of an
abelian variety by a torus. -/
def IsSemiabelian {S : Scheme.{u}} (G : CommGrp (Over S)) : Prop :=
  Smooth G.X.hom ∧ IsSeparated G.X.hom ∧
    ∀ s : S, IsExtensionOfAbelianVarietyByTorus (K := S.residueField s)
      ((Over.pullback (S.fromSpecResidueField s)).mapCommGrp.obj G)

/-- Faltings, Invent. Math. 73 (1983), §2, Lemma 1, over a Noetherian base: for a Noetherian
normal scheme `S`, a dense open `U ⊆ S` and semiabelian schemes `G`, `H` over `S`, every
homomorphism `G_U → H_U` of group schemes over `U` extends uniquely to a homomorphism
`G → H` of group schemes over `S`. -/
theorem main :
    ∀ (S : Scheme.{u}) [IsNoetherian S], IsNormalScheme S →
      ∀ (G H : CommGrp (Over S)), IsSemiabelian G → IsSemiabelian H →
        ∀ U : S.Opens, Dense (U : Set S) →
          ∀ φU : (Over.pullback U.ι).mapCommGrp.obj G ⟶ (Over.pullback U.ι).mapCommGrp.obj H,
            ∃! φ : G ⟶ H, (Over.pullback U.ι).mapCommGrp.map φ = φU := by
  sorry

end OMA.S_mo_332941

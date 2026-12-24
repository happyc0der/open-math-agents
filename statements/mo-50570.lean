import Mathlib

/-!
# Real approximation for homogeneous spaces of linear algebraic groups

Source: https://mathoverflow.net/questions/50570
Asked by Mikhail Borovoi (MathOverflow, 2010-12-28; CC BY-SA). Credit: @happyc0der

## The question

Let X be a smooth geometrically integral variety over ℚ with a ℚ-point. Borovoi says that X has
the real approximation property if X(ℚ) is dense in X(ℝ). Let X be a homogeneous space of a
connected linear algebraic group G over ℚ; since X has a ℚ-point, X = G/H for a ℚ-subgroup H of
G, not necessarily connected. Question 1 asks: does real approximation hold for any homogeneous
space X = G/H of any connected linear algebraic ℚ-group G, where H is not necessarily connected?
He recalls that it holds for tori with H = 1 (Serre), for every connected G with H = 1 (Sansuc)
and for connected H, and writes that in the general case (H not connected) he expects the
negative answer but cannot construct a counterexample. His Question 2 (for every linear
algebraic ℚ-group H, is the localization map H^1(ℚ, H) → H^1(ℝ, H) surjective?) is his
reformulation of Question 1 for G = SL_n (there too he expects a negative answer, given by a
finite non-abelian H); it is not stated separately here. The question has no answers; its one
comment asks for a reference for Serre's result.

## What `main` asserts

`main` asserts the negative answer that Borovoi expects: there are n, a connected linear
algebraic ℚ-group G ⊆ GL_n and a closed ℚ-subgroup H ⊆ G such that X = G/H does not have real
approximation. A proof of `main` answers Question 1 negatively; a disproof of `main` (a proof of
its negation) answers it positively, that is, proves real approximation for all such G/H.

## Modelling choices

* Homogeneous spaces. A homogeneous space of G with a ℚ-point x is G/H with H the stabilizer of
  x, a closed ℚ-subgroup; conversely, for G connected, G/H is smooth (characteristic 0),
  geometrically integral and has the ℚ-point given by H. So the pairs (G, H) with G connected and
  H a closed ℚ-subgroup of G cover exactly the spaces of Question 1.
* Groups. Every linear algebraic group over ℚ is a Zariski-closed subgroup of some GL_n, cut out
  by polynomials with rational coefficients in the n^2 matrix entries (the coordinate ring of GL_n
  is ℚ[x_ij][1/det] and det is a unit on GL_n, so every closed subscheme of GL_n is cut out by
  polynomials in the entries); `pts S K` is the set of
  K-points of the closed subscheme of GL_n defined by the set S of such polynomials, and
  `LinAlgGroupQ n` is such a set `eqns` whose points over `Qbar` (an algebraic closure of ℚ)
  and over ℂ are subgroups of GL_n. In characteristic 0 algebraic groups are smooth (Cartier),
  hence reduced, so every linear algebraic ℚ-group arises this way. Conversely, for any `eqns`
  in `LinAlgGroupQ n` the reduced subscheme of the closed subscheme of GL_n over ℚ cut out by
  `eqns` is a linear algebraic ℚ-group (reducedness is geometric over the perfect field ℚ, a
  reduced closed subscheme over an algebraically closed field whose points form a subgroup is a
  subgroup scheme, and being a subgroup scheme descends from Qbar to ℚ) whose K-points are
  `pts eqns K` for every field K containing ℚ (a K-point of a scheme factors through its
  reduction). The subgroup condition over ℂ follows from the one over
  `Qbar`; it is kept so that the reader need not check this.
* Subgroups. `IsSubgroupOf H G` asks H(Qbar) ⊆ G(Qbar) and H(ℂ) ⊆ G(ℂ) (the second follows from
  the first, by the Nullstellensatz, since both groups are reduced and defined over ℚ).
* Connectedness. `IsConnectedGroup G` asks that G(ℂ) be connected in the classical topology (as
  a subset of the complex n × n matrices). An algebraic group over ℚ is connected iff it is
  geometrically connected iff it is irreducible over ℂ; an irreducible complex variety is
  connected in the classical topology, and if G is not connected then G(ℂ) is a disjoint union
  of finitely many, at least two, Zariski-closed (hence closed) cosets of the identity component.
  So this is connectedness of G.
* X(ℚ) and X(ℝ). Over an algebraically closed field the quotient morphism G → X = G/H is
  surjective on points with the cosets of H as fibres, so X(Qbar) = G(Qbar)/H(Qbar) and
  X(ℂ) = G(ℂ)/H(ℂ), compatibly with the action of Gal(Qbar/ℚ) and of complex conjugation. By
  Galois descent X(ℚ) is the set of Gal(Qbar/ℚ)-fixed cosets and X(ℝ) is the set of cosets
  fixed by complex conjugation. A coset g H is fixed by σ iff g⁻¹ σ(g) ∈ H. So
  `IsRationalPointRep G H g` (g ∈ G(Qbar) with g⁻¹ σ(g) ∈ H(Qbar) for every σ) says that the
  coset g H(Qbar) is a point of X(ℚ), and `IsRealPointRep G H g` (g ∈ G(ℂ) with
  g⁻¹ conj(g) ∈ H(ℂ)) says that the coset g H(ℂ) is a point of X(ℝ); every point of X(ℚ) and of
  X(ℝ) is such a coset. Here g ranges over all of G(Qbar), resp. G(ℂ), not over G(ℚ), resp. G(ℝ).
* The map X(ℚ) → X(ℝ). It sends g H(Qbar) to ι(g) H(ℂ), where ι : Qbar → ℂ is a field embedding
  over ℚ applied entrywise. Its image does not depend on ι: two embeddings differ by an element
  of Gal(Qbar/ℚ), which fixes every coset in X(ℚ). `HasRealApproximation` quantifies over all ι.
* Topology and density. The real topology on X(ℝ) is the subspace topology of the classical
  topology on X(ℂ), and the classical topology on X(ℂ) is the quotient topology of
  G(ℂ) → G(ℂ)/H(ℂ), since this map comes from the smooth surjective morphism G → G/H and is
  therefore open. Open subsets of G(ℂ) are traces of open sets of matrices. As the quotient map is
  open and continuous, X(ℚ) is dense in X(ℝ) iff for every real point g H(ℂ) and every open set
  U of complex n × n matrices containing g there are a rational point g' H(Qbar) and h ∈ H(ℂ)
  with ι(g') h ∈ U. This is `HasRealApproximation G H`.

## Status (context only)

Open. Harari, Nguyễn Mạnh Linh and Lucchini Arteche (arXiv 2605.03168, 2026) study the case
X = SL_n/A with A a finite ℚ-group (which they state is equivalent to Borovoi's Question 2 for
A). They prove real approximation when the Galois action on A factors through a finite 2-group
and for some antisolvable A, recall the abelian case (Sansuc) and the case of constant A over
ℚ, and note that by Lucchini Arteche (Trans. AMS 372, 2019) the Brauer–Manin obstruction does
not interact with real places, so that Colliot-Thélène's conjecture (the Brauer–Manin
obstruction is the only obstruction to weak approximation for homogeneous spaces) would imply a
positive answer in this finite-stabilizer case. They also mention an announced proof by Demeio
(arXiv 2604.18099) of that conjecture for SL_n/A with A solvable. A positive answer in general
would refute `main`. An earlier preprint claiming real approximation for nilpotent stabilizers
(arXiv 1806.09666) carries a note by its author reporting a fatal error on which its results
rely.
-/

namespace OMA.S_mo_50570

/-- An algebraic closure of the rationals. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- The `K`-points of the closed subscheme of `GL_n` over `ℚ` cut out by a set `S` of
polynomials with rational coefficients in the matrix entries: the invertible matrices over `K`
at whose entries every polynomial of `S` vanishes. -/
def pts {n : ℕ} (S : Set (MvPolynomial (Fin n × Fin n) ℚ)) (K : Type) [Field K] [Algebra ℚ K] :
    Set (GL (Fin n) K) :=
  {g | ∀ f ∈ S,
    MvPolynomial.aeval (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0}

/-- A linear algebraic group over `ℚ`, as a Zariski-closed subgroup of `GL_n`: a set of
polynomial equations with rational coefficients in the matrix entries whose solutions over
`Qbar` and over `ℂ` are subgroups of `GL_n`. -/
structure LinAlgGroupQ (n : ℕ) where
  /-- The defining equations. -/
  eqns : Set (MvPolynomial (Fin n × Fin n) ℚ)
  one_mem_bar : (1 : GL (Fin n) Qbar) ∈ pts eqns Qbar
  mul_mem_bar : ∀ a b : GL (Fin n) Qbar,
    a ∈ pts eqns Qbar → b ∈ pts eqns Qbar → a * b ∈ pts eqns Qbar
  inv_mem_bar : ∀ a : GL (Fin n) Qbar, a ∈ pts eqns Qbar → a⁻¹ ∈ pts eqns Qbar
  one_mem_C : (1 : GL (Fin n) ℂ) ∈ pts eqns ℂ
  mul_mem_C : ∀ a b : GL (Fin n) ℂ,
    a ∈ pts eqns ℂ → b ∈ pts eqns ℂ → a * b ∈ pts eqns ℂ
  inv_mem_C : ∀ a : GL (Fin n) ℂ, a ∈ pts eqns ℂ → a⁻¹ ∈ pts eqns ℂ

/-- `H` is a closed subgroup of `G`. -/
def IsSubgroupOf {n : ℕ} (H G : LinAlgGroupQ n) : Prop :=
  pts H.eqns Qbar ⊆ pts G.eqns Qbar ∧ pts H.eqns ℂ ⊆ pts G.eqns ℂ

/-- `G` is connected: `G(ℂ)` is connected in the classical topology of complex matrices. -/
def IsConnectedGroup {n : ℕ} (G : LinAlgGroupQ n) : Prop :=
  IsConnected ((fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) '' pts G.eqns ℂ)

/-- The action of `σ ∈ Gal(Qbar/ℚ)` on `GL_n(Qbar)`, entrywise. -/
noncomputable def galGL {n : ℕ} (σ : Qbar ≃ₐ[ℚ] Qbar) : GL (Fin n) Qbar →* GL (Fin n) Qbar :=
  Matrix.GeneralLinearGroup.map (σ : Qbar →+* Qbar)

/-- Complex conjugation on `GL_n(ℂ)`, entrywise. -/
noncomputable def conjGL {n : ℕ} : GL (Fin n) ℂ →* GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.map (starRingEnd ℂ)

/-- `g ∈ G(Qbar)` represents a point of `X(ℚ)` for `X = G/H`: the coset `g H(Qbar)` is fixed by
every element of `Gal(Qbar/ℚ)`. -/
def IsRationalPointRep {n : ℕ} (G H : LinAlgGroupQ n) (g : GL (Fin n) Qbar) : Prop :=
  g ∈ pts G.eqns Qbar ∧ ∀ σ : Qbar ≃ₐ[ℚ] Qbar, g⁻¹ * galGL σ g ∈ pts H.eqns Qbar

/-- `g ∈ G(ℂ)` represents a point of `X(ℝ)` for `X = G/H`: the coset `g H(ℂ)` is fixed by
complex conjugation. -/
def IsRealPointRep {n : ℕ} (G H : LinAlgGroupQ n) (g : GL (Fin n) ℂ) : Prop :=
  g ∈ pts G.eqns ℂ ∧ g⁻¹ * conjGL g ∈ pts H.eqns ℂ

/-- Real approximation for `X = G/H`: `X(ℚ)` is dense in `X(ℝ)`. For every embedding
`ι : Qbar → ℂ`, every real point `g H(ℂ)` and every open set `U` of complex matrices containing
`g`, some rational point `g' H(Qbar)` has a representative `ι(g') h` (with `h ∈ H(ℂ)`) in `U`. -/
def HasRealApproximation {n : ℕ} (G H : LinAlgGroupQ n) : Prop :=
  ∀ (ι : Qbar →ₐ[ℚ] ℂ) (g : GL (Fin n) ℂ), IsRealPointRep G H g →
    ∀ U : Set (Matrix (Fin n) (Fin n) ℂ), IsOpen U → (g : Matrix (Fin n) (Fin n) ℂ) ∈ U →
      ∃ g' : GL (Fin n) Qbar, IsRationalPointRep G H g' ∧
        ∃ h ∈ pts H.eqns ℂ,
          ((Matrix.GeneralLinearGroup.map (ι : Qbar →+* ℂ) g' * h : GL (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ) ∈ U

/-- Borovoi's Question 1, with the negative answer he expects: some homogeneous space `G/H` of a
connected linear algebraic `ℚ`-group `G`, with `H` a closed `ℚ`-subgroup, does not have real
approximation. -/
theorem main :
    ∃ (n : ℕ) (G H : LinAlgGroupQ n),
      IsConnectedGroup G ∧ IsSubgroupOf H G ∧ ¬ HasRealApproximation G H := by
  sorry

end OMA.S_mo_50570

import Mathlib

/-!
# Reducing mod p complex representations of finite reductive groups

Source: https://arxiv.org/abs/1810.10492 (G. Lusztig), Conjecture 2.3, setting of 0.1, 1.1 and 1.2
Credit: @pankajarm

The conjecture. Let Γ = G(F_p), where G is almost simple, simply connected and split over F_p and
p is sufficiently large (0.1); let k be an algebraic closure of F_p, R_p^+ Γ the classes of actual
representations of Γ over k and ρ ↦ ρ-bar the Brauer-Nesbitt reduction (0.1); let U be the
unipotent representations of Γ, W the Weyl group, J its near involutions and R_{α_w} the
representations of 1.2. Conjecture 2.3: there are nonzero M_w in R_p^+ Γ (w in J) such that
(a) ρ-bar = Σ_{w ∈ J} (ρ : R_{α_w}) M_w for every ρ in U; moreover they can be taken with
(i) M_w a Z-combination of Weyl modules V(λ) with λ very close to (p - 1)λ_{L(w)} (see 1.1);
(ii) dim M_w = π_w(p) with π_w in Q[t] independent of p, and an involution w ↔ w~ of J with
t^ν π_w(1/t) = ±π_w~(t) and L(w~) = I - L(w), where ν is the length of the longest element;
(iii) the t-adic order c(w) of π_w is the value of the a-function on the two-sided cell of w.
In (iii) the paper prints π_w ∈ t^{c(w)} Q[t], π_w ∉ t^{c(w)-1} Q[t], which read literally can
never hold; the printed t^{c(w)-1} is read as t^{c(w)+1}, i.e. c(w) is the order of vanishing of
π_w at t = 0, as the A_3 values of 2.1 confirm (δ(2) = p(2p^2+1)/3, δ(13) and δ(121) have orders
1, 2 and 3) and as arXiv 2502.09605 (Conjecture 1.3 iii) prints it.

What main states: (a), (i), (ii) and (iii) for G = SL_n (type A_{n-1}), for every n ≥ 2. In this
type:
* Γ = SL_n(F_p) (`Gam`); W = S_n acting on Fin n, I = {0, ..., n-2} with i standing for the simple
  reflection s_i = (i, i+1) (`simpleIdx`), L(w) = {i : l(s_i w) < l(w)} (`leftDesc`), ν = n(n-1)/2.
* J is the set of involutions of S_n (W is of classical type, 1.2) (`J`).
* The two-sided cells of S_n are the fibres of the Robinson-Schensted shape (Kazhdan-Lusztig),
  computed by Greene's theorem (`greene`, `shape`; the identity has shape (n)), and the a-function
  on the cell of shape λ is n(λ) = Σ_i i λ_i (`nfun`).
* The unipotent representations of SL_n(F_p) are the ρ_λ, λ a partition of n (restrictions of the
  unipotent representations of GL_n(F_p), all in the principal series), and R_{α_w} = ρ_{shape w}
  for w in J, so (ρ : R_{α_w}) is 1 if ρ ≅ ρ_{shape w} and 0 otherwise (as in the A_1, A_2, A_3
  lists of 1.3). By Young's rule the multiplicity of ρ_ν in the permutation representation on
  Γ/P_μ (P_μ the standard parabolic of block sizes μ) is the Kostka number K_{νμ}, nonzero iff ν
  dominates μ; so ρ_λ is the irreducible representation with a nonzero P_λ-fixed vector and no
  nonzero P_μ-fixed vector for every partition μ strictly dominating λ (`IsUnipLabel`).
* Classes in R_p Γ are equal iff their Brauer characters agree on p-regular elements (Brauer), and
  ρ-bar has Brauer character χ_ρ there. Brauer characters are taken with an injective
  multiplicative φ : k → ℂ (`brauer`); such φ correspond to the fixed φ of 0.1 (φ lifts the
  eigenvalues), and main asks the conclusion for each of them, M_w allowed to depend on φ. This is
  equivalent to the paper's single fixed φ: two such φ differ by an element of Gal(Q(μ_{p'})/Q),
  μ_{p'} the roots of unity of order prime to p; the unipotent characters of SL_n(F_p) are
  rational-valued (Z-combinations of the permutation characters on the Γ/P_μ) and the Schur
  polynomials of (i) have integer coefficients, so the same M_w and the same coefficients work
  for every φ.
* Representations are matrix representations (every finite dimensional one is isomorphic to one);
  M_w is a nonzero representation over k of dimension d_w = π_w(p).
* Clause (i). A dominant weight λ = Σ_{i ∈ I} μ_i ϖ_i (ϖ_i the fundamental weights) is given by
  `mu : Fin n → ℕ` (the coordinate n-1 is unused), and λ_{L(w)} has coordinates 1 on L(w) and 0
  elsewhere. The Weyl module V(λ) has the character of the Schur polynomial s_ν of the partition
  ν_k = Σ_{i ∈ I, k ≤ i} μ_i (`wtPart`), so its restriction to Γ has Brauer character
  s_ν(φ x_1, ..., φ x_n) at a p-regular g with eigenvalues x_1, ..., x_n in k (`eigC`,
  `weylBrauer`); s_ν is computed by the dual Jacobi-Trudi identity s_ν = det (e_{ν'_a - a + b}),
  with e_m = 0 for m < 0 (`esymmZ`, `conjPart`, `schurAt`). Very close is read as
  |μ_i - (p - 1)[i ∈ L(w)]| ≤ C for every i ∈ I, for one bound C that does not depend on p, w or
  φ (main asks for some C; the integer coefficients may depend on p, as 2.3(i) asks for no other
  uniformity). Up to changing the bound, this is the precise form of (i) used by
  Bezrukavnikov, Finkelberg, Kazhdan and Morton-Ferguson (arXiv 2502.09605, Def 6.1 and Cor 5.3:
  λ - (q - 1)ϖ_{I(w)} lies in the W-orbit of a dominant weight below a fixed γ). Like them, main
  allows every dominant λ; 1.1 only names V(λ) ∈ R_p^+ Γ for p-restricted λ, a stronger
  requirement, so main follows from the conjecture under either reading.
Left out: the other types, which need Deligne-Lusztig characters, Kazhdan-Lusztig cells and the
leading coefficients c_{w,E}, none of which are in Mathlib, and the remark on F_{p^n}. Hence a
disproof of main is a counterexample to the conjecture (for any reading of very close that bounds
the distance independently of p), while a proof of main settles only type A, with very close read
as bounded distance; the site rule that a solution is a proof of the conjecture as stated in the
paper should not be applied to a proof of main as if it proved the whole conjecture.
Status: open; a disproof at n = 5 is claimed but not settled. The paper (2.1, 2.2, 2.4) settles
A_1, A_2, A_3 (n = 2, 3, 4 here; also B_2, G_2) and reports similar evidence for A_4.
Bezrukavnikov, Finkelberg, Kazhdan and Morton-Ferguson (arXiv 2502.09605, v2, 30 Mar 2026) prove
(a) in every type with explicit, possibly virtual, M_w (Thm 1.2; they agree with Lusztig's in A_1,
A_2, A_3, B_2, G_2), prove their precise (i) for these M_w (Cor 5.3) and prove that t^{c(w)}
divides dim M_w (Prop 5.6). In type A_4 their M_{s2s3s2} and M_{s1s2s3s4s3s2s1} violate (ii)
(Prop 5.5), and M_{s2s3s2} = L(0,q-1,q-1,0) - L(q-2,0,0,q-2) is not an actual module (Prop 5.8).
Their Cor 6.7 claims that for SL_5 no family satisfying (a) and their (i) consists of actual
modules (Props 5.8 and 6.4, for each large q) or, for M_w depending polynomially on q (Def 6.5),
satisfies (ii); the first half would make main false at n = 5. This is a claim, not a settled
result: the proof of their Prop 6.4 uses that a combination of V(λ) with λ near (q - 1)ϖ_I can be
rewritten as a combination of L(λ) with λ near (q - 1)ϖ_I (then, by Steinberg's tensor product
theorem, near (q - 1)ϖ_I or near 0), and their own Prop 5.8 contradicts that, since V(0,q-2,q-2,0)
contains L(q-2,0,0,q-2). Clause (i) is load-bearing: without it, moving V(q-2,0,0,q-2) from
M_{s1s2s3s4s3s2s1} to M_{s2s3s2} gives two actual modules (by their Prop 5.8), of dimensions
11/24 p^7 + 1/2 p^5 + 1/24 p^3 and 1/24 p^7 + 1/2 p^5 + 11/24 p^3, which together with the other
four members of the cell of shape (3,1,1) satisfy (ii) and (iii), so this obstruction disappears.
The site record (open as stated, not re-checked against later work) predates this check.

Correction: the merged main stated only the G_2 dimension identities of 2.1, 2.2 and 2.4,
polynomial identities in p that hold for every p and that the paper itself settles, not the
conjecture; main now states Conjecture 2.3 (a), (i), (ii) and (iii) for all groups SL_n, with
Brauer reduction, unipotent representations, J, the multiplicities (ρ : R_{α_w}) and the Brauer
characters of Weyl modules made explicit, and the definitions dimG2 and V, used only by the G_2
identities, were removed.
-/

namespace OMA.S_arxiv_1810_10492

open Polynomial Finset

/-- The finite group Γ = SL_n(F_p), the F_p-points of the simply connected split group SL_n. -/
abbrev Gam (n p : ℕ) := Matrix.SpecialLinearGroup (Fin n) (ZMod p)

/-- The Brauer character at `g` of a representation `σ` over a field `k` (in main: the algebraic
closure of F_p), computed with a multiplicative map `φ : k → ℂ`: the sum of the values of `φ` at
the eigenvalues of `σ g`, counted with multiplicity. -/
noncomputable def brauer {G : Type*} [Group G] {k : Type*} [Field k] (φ : k →*₀ ℂ) {d : ℕ}
    (σ : G →* Matrix.GeneralLinearGroup (Fin d) k) (g : G) : ℂ :=
  ((((σ g : Matrix.GeneralLinearGroup (Fin d) k) : Matrix (Fin d) (Fin d) k).charpoly.roots).map φ).sum

/-- A complex matrix representation is irreducible: it has positive degree and its only invariant
subspaces are 0 and the whole space. -/
def IsIrred {G : Type*} [Group G] {m : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  0 < m ∧ ∀ U : Submodule ℂ (Fin m → ℂ),
    (∀ g : G, ∀ v ∈ U,
      ((ρ g : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ).mulVec v ∈ U) →
      U = ⊥ ∨ U = ⊤

/-- A partition of n, written λ_0 ≥ λ_1 ≥ ... ≥ λ_{n-1} ≥ 0 with sum n. -/
def IsPartition (n : ℕ) (la : Fin n → ℕ) : Prop := Antitone la ∧ ∑ i, la i = n

/-- Dominance order: `Dominates la mu` means that every partial sum λ_0 + ... + λ_{k-1} is at
least μ_0 + ... + μ_{k-1}. -/
def Dominates {n : ℕ} (la mu : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, ∑ i : Fin n with i.val < k, mu i ≤ ∑ i : Fin n with i.val < k, la i

/-- The block of the index `j` for the block sizes λ_0, λ_1, ...: the number of `k` with
λ_0 + ... + λ_k ≤ j. -/
def block {n : ℕ} (la : Fin n → ℕ) (j : Fin n) : ℕ :=
  #{k : Fin n | ∑ i : Fin n with i ≤ k, la i ≤ j.val}

/-- Membership in the standard parabolic subgroup P_λ of SL_n(F_p): block upper triangular
matrices with diagonal blocks of sizes λ_0, λ_1, ... (P_(1,...,1) is the upper triangular Borel
subgroup, P_(n,0,...,0) is the whole group). -/
def InParabolic {n p : ℕ} (la : Fin n → ℕ) (g : Gam n p) : Prop :=
  ∀ i j : Fin n, block la j < block la i → (g : Matrix (Fin n) (Fin n) (ZMod p)) i j = 0

/-- The representation `ρ` has a nonzero vector fixed by every element satisfying `H`. -/
def HasFixed {G : Type*} [Group G] {m : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (H : G → Prop) : Prop :=
  ∃ v : Fin m → ℂ, v ≠ 0 ∧ ∀ g, H g →
    ((ρ g : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ).mulVec v = v

/-- For an irreducible `ρ`, this says `ρ ≅ ρ_λ`, the unipotent representation of SL_n(F_p) labelled
by the partition λ: `ρ` has a nonzero P_λ-fixed vector and no nonzero P_μ-fixed vector for any
partition μ strictly dominating λ (Young's rule with Kostka numbers, see the module docstring). -/
def IsUnipLabel {n p m : ℕ} (la : Fin n → ℕ) (ρ : Gam n p →* Matrix.GeneralLinearGroup (Fin m) ℂ) :
    Prop :=
  HasFixed ρ (InParabolic la) ∧
    ∀ mu : Fin n → ℕ, IsPartition n mu → Dominates mu la → mu ≠ la → ¬ HasFixed ρ (InParabolic mu)

/-- J, the near involutions of W = S_n: in type A exactly the involutions. -/
abbrev J (n : ℕ) := {w : Equiv.Perm (Fin n) // w * w = 1}

/-- `S` is the set of positions of an increasing subsequence of the word w(0) w(1) ... w(n-1). -/
abbrev IsIncr {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → w i < w j

/-- Greene's invariant: the largest size of a union of `k` increasing subsequences of `w`. -/
def greene {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Finset (Fin n))).filter (fun S => ∀ m, IsIncr w (S m))).sup
    (fun S => (Finset.univ.biUnion S).card)

/-- The Robinson-Schensted shape of `w` (Greene's theorem): λ_k = greene w (k+1) - greene w k.
The two-sided Kazhdan-Lusztig cells of S_n are its fibres. -/
def shape {n : ℕ} (w : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun k => greene w (k.val + 1) - greene w k.val

/-- n(λ) = Σ_i i λ_i, the value of the a-function on the two-sided cell of shape λ. -/
def nfun {n : ℕ} (la : Fin n → ℕ) : ℕ := ∑ k, k.val * la k

/-- The index set I of simple reflections: i stands for s_i = (i, i+1), for i + 1 < n. -/
def simpleIdx (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val + 1 < n)

/-- L(w) = {i ∈ I : l(s_i w) < l(w)}, that is, the value i+1 comes before the value i in the word
w(0) w(1) ... w(n-1). -/
def leftDesc {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ h : i.val + 1 < n, w.symm ⟨i.val + 1, h⟩ < w.symm i)

/-- ν = n(n-1)/2, the length of the longest element of S_n. -/
def nu (n : ℕ) : ℕ := n * (n - 1) / 2

/-- The elementary symmetric function e_m of the elements of a multiset, with e_m = 0 for m < 0
(it is also 0 when m exceeds the size of the multiset). The index is an integer so that negative
indices give 0 and not e_0 = 1. -/
def esymmZ {R : Type*} [CommSemiring R] (s : Multiset R) (m : ℤ) : R :=
  if 0 ≤ m then s.esymm m.toNat else 0

/-- The conjugate partition: its part λ'_a (a = 0, 1, ...) is the number of `k` with a < λ_k. -/
def conjPart {n : ℕ} (la : Fin n → ℕ) (a : ℕ) : ℕ := #{k : Fin n | a < la k}

/-- The Schur polynomial s_λ evaluated at the elements of a multiset `s`, by the dual Jacobi-Trudi
identity s_λ = det (e_{λ'_a - a + b}) over a, b < λ_0, the largest part of λ. -/
def schurAt {R : Type*} [CommRing R] {n : ℕ} (la : Fin n → ℕ) (s : Multiset R) : R :=
  (Matrix.of fun a b : Fin (Finset.univ.sup la) =>
    esymmZ s ((conjPart la a.val : ℤ) - a.val + b.val)).det

/-- The partition ν of the dominant weight Σ_{i ∈ I} μ_i ϖ_i of SL_n: ν_k = Σ_{i ∈ I, k ≤ i} μ_i
(the fundamental weight ϖ_i, i ∈ I, has the partition (1, ..., 1, 0, ..., 0) with i + 1 ones; the
coordinate n - 1 of `mu` is not used). -/
def wtPart {n : ℕ} (mu : Fin n → ℕ) : Fin n → ℕ :=
  fun k => ∑ i ∈ simpleIdx n, if k ≤ i then mu i else 0

/-- The eigenvalues of `g` in `k` (the roots of its characteristic polynomial, with multiplicity),
sent to ℂ by `φ`. -/
noncomputable def eigC {n p : ℕ} [Fact p.Prime] (φ : AlgebraicClosure (ZMod p) →*₀ ℂ)
    (g : Gam n p) : Multiset ℂ :=
  (((g : Matrix (Fin n) (Fin n) (ZMod p)).map
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).charpoly.roots).map φ

/-- The Brauer character at a p-regular `g` of the Weyl module V(Σ_{i ∈ I} μ_i ϖ_i) restricted to
Γ = SL_n(F_p): by the Weyl character formula, the Schur polynomial of `wtPart mu` at the
φ-images of the eigenvalues of `g`. -/
noncomputable def weylBrauer {n p : ℕ} [Fact p.Prime] (φ : AlgebraicClosure (ZMod p) →*₀ ℂ)
    (mu : Fin n → ℕ) (g : Gam n p) : ℂ :=
  schurAt (wtPart mu) (eigC φ g)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ (π : J n → ℚ[X]) (τ : J n → J n) (C : ℕ),
      (∀ w, τ (τ w) = w) ∧
      (∀ w, leftDesc (τ w).1 = simpleIdx n \ leftDesc w.1) ∧
      (∀ w, (∀ t : ℚ, t ≠ 0 → t ^ nu n * (π w).eval t⁻¹ = (π (τ w)).eval t) ∨
            (∀ t : ℚ, t ≠ 0 → t ^ nu n * (π w).eval t⁻¹ = -(π (τ w)).eval t)) ∧
      (∀ w, (π w).natTrailingDegree = nfun (shape w.1)) ∧
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ φ : AlgebraicClosure (ZMod p) →*₀ ℂ, Function.Injective φ →
        ∃ (d : J n → ℕ)
          (M : ∀ w, Gam n p →* Matrix.GeneralLinearGroup (Fin (d w)) (AlgebraicClosure (ZMod p))),
          (∀ w, 0 < d w ∧ (d w : ℚ) = (π w).eval (p : ℚ)) ∧
          (∀ w, ∃ c : (Fin n → ℕ) →₀ ℤ,
            (∀ mu ∈ c.support, ∀ i ∈ simpleIdx n,
              |(mu i : ℤ) - (if i ∈ leftDesc w.1 then (p : ℤ) - 1 else 0)| ≤ (C : ℤ)) ∧
            ∀ g : Gam n p, Nat.Coprime (orderOf g) p →
              brauer φ (M w) g = ∑ mu ∈ c.support, (c mu : ℂ) * weylBrauer φ mu g) ∧
          ∀ la : Fin n → ℕ, IsPartition n la →
          ∀ (m : ℕ) (ρ : Gam n p →* Matrix.GeneralLinearGroup (Fin m) ℂ), IsIrred ρ →
            IsUnipLabel la ρ →
          ∀ g : Gam n p, Nat.Coprime (orderOf g) p →
            Matrix.trace ((ρ g : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
              ∑ w ∈ Finset.univ.filter (fun w : J n => shape w.1 = la), brauer φ (M w) g := by
  sorry

end OMA.S_arxiv_1810_10492

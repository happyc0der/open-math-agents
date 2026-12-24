import Mathlib

/-!
# The McKay–Navarro (Galois–McKay) conjecture

Source: https://arxiv.org/abs/2010.14837 (B. Johansson, On the inductive McKay–Navarro condition
for finite groups of Lie type in their defining characteristic), Introduction and Section 2.1;
the conjecture is due to Navarro (Ann. of Math. 160 (2004)).

Claim (as the site poses it): for every finite group `G`, every prime `ℓ`, every Sylow
`ℓ`-subgroup `P` of `G` and every `σ ∈ 𝓗`,
`#{χ ∈ Irr_ℓ'(G) : χ^σ = χ} = #{ψ ∈ Irr_ℓ'(N_G(P)) : ψ^σ = ψ}`.
Here `Irr_ℓ'(H)` is the set of irreducible complex characters of `H` of degree prime to `ℓ`,
`𝓗` is the subgroup of `Gal(ℚ(e^(2πi/|G|))/ℚ)` of those `σ` for which there is an integer
`e ≥ 0` with `σ(ζ) = ζ^(ℓ^e)` for every root of unity `ζ` of this field of order prime to `ℓ`,
and `χ^σ(g) = σ(χ(g))`. The case `σ = 1` is the McKay conjecture. The paper verifies the
inductive McKay–Navarro condition of Navarro, Späth and Vallejo, which yields the conjecture
once it holds for all finite simple groups, for the remaining groups of Lie type in their
defining characteristic. Status: open; the case `ℓ = 2` was completed by Ruhstorfer and
Schaeffer Fry (arXiv 2211.14237).

Conventions.
- Irreducible complex characters of a finite group `H` are the characters of simple objects of
  `FDRep ℂ H` (as in `statements/wp-mckay-conjecture.lean`), and the degree is the dimension.
  Non-isomorphic irreducible representations have distinct characters, and a finite group has
  finitely many irreducible characters, so `Set.ncard` counts the characters in each set.
- `σ ∈ 𝓗` is a ring automorphism `σ` of `ℂ` with some `e : ℕ` such that `σ ζ = ζ ^ (ℓ ^ e)` for
  every `ζ` with `ζ ^ |G| = 1` whose order is prime to `ℓ`. This is equivalent: the character
  values of `G` and of its subgroups lie in `ℚ(e^(2πi/|G|))`, every automorphism of `ℂ` maps this
  field onto itself, and every automorphism of the field extends to `ℂ`. Its roots of unity of
  order prime to `ℓ` are the `|G|`-th roots of unity of order prime to `ℓ` and, when `|G|` and
  `ℓ` are odd, their negatives, on which the condition holds automatically since `ℓ ^ e` is odd.
  The paper takes `𝓗` inside `Gal(ℚ^ab/ℚ)` with an exponent `n ∈ ℤ`; restricted to
  `ℚ(e^(2πi/|G|))` this gives the same automorphisms, since `ℓ` is invertible modulo the order
  of each root of unity of order prime to `ℓ`, so a negative exponent can be made nonnegative.
- `N_G(P)` is `Subgroup.normalizer (P : Set G)`, a group in its own right.

Correction: main used to state Lemma 4.2 of the paper (TeX label `lemmaHR`) (`𝓗` acts trivially on the
odd-degree irreducible characters of `R = Sym_n(2) ⋊ U_n(2)`, a Sylow 2-subgroup of
`Sp_2n(2)`), together with `R/R' ≅ (C₂)^(n+1)` from its proof. That is an elementary fact about
one family of 2-groups, proved in five lines in the paper, and not the conjecture the site poses,
so a proof of it would settle nothing. main now states the McKay–Navarro conjecture for all
finite groups, primes, Sylow subgroups and `σ ∈ 𝓗`, and the definitions `SymMat2`, `Unitri2`,
`unitriInv`, `RGroup` and `rGroupInstance`, used only by the old main, are removed.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2010_14837

open CategoryTheory

/-- `Irr_ℓ'(H)`: the irreducible complex characters of `H` of degree prime to `ℓ`, that is, the
characters of the simple objects of `FDRep ℂ H` whose dimension is not divisible by `ℓ`. -/
def IrrPrimeTo (H : Type) [Group H] (ℓ : ℕ) : Set (H → ℂ) :=
  {χ | ∃ V : FDRep ℂ H, Simple V ∧ V.character = χ ∧ ¬ ℓ ∣ Module.finrank ℂ V}

/-- `{χ ∈ Irr_ℓ'(H) : χ^σ = χ}`, where `χ^σ` is the character `h ↦ σ (χ h)`. -/
def FixedIrrPrimeTo (H : Type) [Group H] (ℓ : ℕ) (σ : ℂ ≃+* ℂ) : Set (H → ℂ) :=
  {χ | χ ∈ IrrPrimeTo H ℓ ∧ ∀ h, σ (χ h) = χ h}

/-- The McKay–Navarro (Galois–McKay) conjecture: for every finite group `G`, prime `ℓ`, Sylow
`ℓ`-subgroup `P` and `σ ∈ 𝓗` (an automorphism of `ℂ` acting as `ζ ↦ ζ ^ (ℓ ^ e)` on the roots
of unity of order dividing `|G|` and prime to `ℓ`), `σ` fixes as many characters in `Irr_ℓ'(G)`
as in `Irr_ℓ'(N_G(P))`. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime] (P : Sylow ℓ G) (σ : ℂ ≃+* ℂ),
      (∃ e : ℕ, ∀ ζ : ℂ, ζ ^ Nat.card G = 1 → Nat.Coprime (orderOf ζ) ℓ → σ ζ = ζ ^ (ℓ ^ e)) →
      (FixedIrrPrimeTo G ℓ σ).ncard =
        (FixedIrrPrimeTo (Subgroup.normalizer (P : Set G)) ℓ σ).ncard := by
  sorry

end OMA.S_arxiv_2010_14837

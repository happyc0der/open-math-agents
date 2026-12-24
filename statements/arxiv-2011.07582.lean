import Mathlib

/-!
# Factorials modulo a prime hit residues with Poisson frequencies

Cristian Cobeli and Alexandru Zaharescu, *Factorials (mod p) and the average
of modular mappings*, arXiv:2011.07582, the conjecture of the abstract; its case
λ = 1 is Conjecture 2 of the paper. https://arxiv.org/abs/2011.07582

Let p be prime and let n/p → λ. Conjecture: for each fixed k ≥ 0, the proportion of
residues y modulo p for which exactly k of the numbers 1!, 2!, ..., n! are congruent
to y tends to λ^k e^(-λ) / k! as p → ∞. For n = p - 1 (λ = 1) this is Conjecture 2,
and its case k = 0 is Stauduhar's conjecture that about p/e residues are not
factorials. Here `factorialMod p n` is the sequence 1!, ..., n! modulo p (position
i holds (i + 1)! mod p), `observed f Finset.univ k` counts the residues hit exactly
k times, and the proportion is taken over all p residues 0, ..., p - 1, as in
Table 2 of the paper. The limit is stated along every sequence of primes p i → ∞
with n i < p i and n i / p i → t, for each t with 0 < t ≤ 1, the range of all the
results of the paper. Past λ = 1 the claim is false: j! ≡ 0 (mod p) for every
j ≥ p, so the residues other than 0 receive only p - 1 hits in all, while a Poisson
limit of mean λ > 1 would give them more than p. For the same reason the condition
n < p loses nothing at λ = 1: for n ≥ p only the count of the residue 0 changes.

Correction: the previous `main` was equation (4) of the paper, the exact average
C(n, k)(M - 1)^(n - k) / M^n of the proportion over all maps Fin n → Fin M. That
identity is elementary, gives the random-sequence limit that the problem page lists
as known, and mentions neither primes nor factorials, while the problem asks for the
Poisson limit law of the factorials modulo p. `main` now states that law for 0 < λ ≤ 1; `fiber` and
`observed` are unchanged and `factorialMod` is new.
-/

open Filter Topology

namespace OMA.S_arxiv_2011_07582

def fiber {n M : ℕ} (f : Fin n → Fin M) (y : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i = y

def observed {n M : ℕ} (f : Fin n → Fin M) (s : Finset (Fin M)) (k : ℕ) : ℕ :=
  (s.filter fun y => (fiber f y).card = k).card

/-- The sequence 1!, 2!, ..., n! modulo p as a map from positions to residues:
position i : Fin n holds (i + 1)! mod p. The hypothesis 0 < p makes the remainder a
residue in Fin p. -/
def factorialMod (p n : ℕ) (hp : 0 < p) : Fin n → Fin p :=
  fun i => ⟨(i.val + 1).factorial % p, Nat.mod_lt _ hp⟩

/-- For every k and every t with 0 < t ≤ 1, along any sequence of primes p i → ∞ with
n i < p i and n i / p i → t, the proportion of residues modulo p i hit exactly k times
by 1!, ..., (n i)! tends to t ^ k / k! * e^(-t). -/
theorem main : ∀ (k : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ (p n : ℕ → ℕ) (hp : ∀ i, (p i).Prime), (∀ i, n i < p i) →
      Tendsto p atTop atTop →
      Tendsto (fun i => (n i : ℝ) / (p i : ℝ)) atTop (𝓝 t) →
      Tendsto (fun i =>
          (observed (factorialMod (p i) (n i) (hp i).pos) Finset.univ k : ℝ) / (p i : ℝ))
        atTop (𝓝 (t ^ k / (k.factorial : ℝ) * Real.exp (-t))) := by
  sorry

end OMA.S_arxiv_2011_07582

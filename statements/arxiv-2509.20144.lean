import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

namespace OMA.S_arxiv_2509_20144

/-- The monic irreducible local factors index the places above p. -/
abbrev LocalFactor (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) :=
  {f : Polynomial ℚ_[p] // f.Monic ∧ Irreducible f ∧ f ∣ g.map (algebraMap ℚ ℚ_[p])}

/-- A unit of the localization of the integer ring at p. -/
def IsPUnit (p : ℕ) {g : Polynomial ℚ} (x : AdjoinRoot g) : Prop :=
  ∃ y : AdjoinRoot g, x * y = 1 ∧
    (∃ m : ℕ, IsIntegral ℤ ((p : AdjoinRoot g) ^ m * x)) ∧
    (∃ m : ℕ, IsIntegral ℤ ((p : AdjoinRoot g) ^ m * y))

/-- The local value of x: its image under the embedding of K = Q[X]/(g) into the completion
Q_p[X]/(f) at the place f, which sends the class of X to the root of f. -/
noncomputable def localValue (p : ℕ) [Fact p.Prime] {g : Polynomial ℚ}
    (hg : g.Monic) (x : AdjoinRoot g) (f : LocalFactor p g) : AdjoinRoot f.val :=
  ((AdjoinRoot.modByMonicHom hg x).map (algebraMap ℚ ℚ_[p])).eval₂
    (algebraMap ℚ_[p] (AdjoinRoot f.val)) (AdjoinRoot.root f.val)

/-- A local unit, an element of U_f: a unit of the integral closure of Z_p in the local field
Q_p[X]/(f), which is its valuation ring. -/
def IsLocalUnit (p : ℕ) [Fact p.Prime] {f : Polynomial ℚ_[p]} (y : AdjoinRoot f) : Prop :=
  ∃ z : AdjoinRoot f, y * z = 1 ∧ IsIntegral ℤ_[p] y ∧ IsIntegral ℤ_[p] z

/-- x lies in E^P, the P-units of K: x has valuation zero at every finite place other than P,
that is, x is a unit of O_K[1/p] (IsPUnit) that is a local unit at every place above p
other than P. -/
def IsPlaceUnit (p : ℕ) [Fact p.Prime] {g : Polynomial ℚ} (hg : g.Monic)
    (P : LocalFactor p g) (x : AdjoinRoot g) : Prop :=
  IsPUnit p x ∧ ∀ q : LocalFactor p g, q ≠ P → IsLocalUnit p (localValue p hg x q)

/-- The map tau_P from E^P to the direct sum of the groups U_q / U_q^p over the places q above p
other than P, sending x to its local classes, is surjective: for every family of local units u_q
there is x in E^P with x = u_q * w_q ^ p for some local unit w_q, at every such place q. -/
def TauSurjective (p : ℕ) [Fact p.Prime] {g : Polynomial ℚ} (hg : g.Monic)
    (P : LocalFactor p g) : Prop :=
  ∀ u : (q : LocalFactor p g) → AdjoinRoot q.val, (∀ q, q ≠ P → IsLocalUnit p (u q)) →
    ∃ x : AdjoinRoot g, IsPlaceUnit p hg P x ∧ ∀ q : LocalFactor p g, q ≠ P →
      ∃ w : AdjoinRoot q.val, IsLocalUnit p w ∧ localValue p hg x q = u q * w ^ p

/-- p is unramified in K: the ring O_K / p O_K is reduced, where O_K is the integral closure of
Z in K (equivalently, p O_K is a product of distinct prime ideals). -/
def IsUnramified (p : ℕ) (g : Polynomial ℚ) : Prop :=
  IsReduced (integralClosure ℤ (AdjoinRoot g) ⧸
    Ideal.span {(p : integralClosure ℤ (AdjoinRoot g))})

/-- K = Q[X]/(g) is totally real: every complex root of g is real. -/
def IsTotallyReal (g : Polynomial ℚ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z g = 0 → z.im = 0

/-- Conjecture 5.4 of arXiv:2509.20144: for a totally real number field K = Q[X]/(g) there are
at most finitely many primes p, unramified in K, such that tau_P is surjective for no place P of
K above p (the wording of versions 1 and 2 of the paper; the criterion of its Theorem B is a
surjective tau_P at some place P above p).

Correction: main used to state the Gross–Kuz’min conjecture in its Gross regulator form (the
paper's Conjecture 4.2, cited only as background) for every number field and every prime. The
problem is Conjecture 5.4, which is restricted to totally real fields, allows finitely many
exceptional primes and concerns the maps tau_P, and neither statement is known to imply the
other. main now states Conjecture 5.4; LocalFactor and IsPUnit are unchanged, localValue is the
local value formerly computed inside logNorm, and iwasawaLog and logNorm were removed. -/
theorem main :
    ∀ (g : Polynomial ℚ) (hg : g.Monic), Irreducible g → IsTotallyReal g →
      {p : ℕ | ∃ _ : Fact p.Prime, IsUnramified p g ∧
        ∀ P : LocalFactor p g, ¬ TauSurjective p hg P}.Finite := by
  sorry

end OMA.S_arxiv_2509_20144

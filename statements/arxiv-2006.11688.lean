import Mathlib

/-!
# Orbit closure containments among cubic surfaces with infinitely many singular points

Eunice Sukarto, *Orbit and Orbit Closure Containments for Cubic Surfaces*, Section 5
(Tables 1 and 2). https://arxiv.org/abs/2006.11688

`GL(4, ℂ)` acts on cubic forms in `x1, x2, x3, x4` (here `X 0, X 1, X 2, X 3`) by linear
substitution, `g • v = v ∘ g`: each `x_i` becomes `∑ j, g_ij x_j` (Sections 1 and 2). The orbit
closure of `v` is the Zariski closure of its orbit in the space of cubic forms, which by
Chevalley equals the Euclidean closure. Section 5 speaks of `PGL(4, ℂ)` acting on the surfaces;
since `GL(4, ℂ)` contains the scalars, which multiply a cubic form by every nonzero constant, the
containments are the same. Cubic surfaces with infinitely many singular points have 13 normal
forms (Table 1), lying in pairwise distinct orbits. Table 2 records, for each ordered pair
(row, column), whether the orbit closure of row is contained in that of column, that is
(Lemma 4.2 (i)), whether row lies in the orbit closure of column. The paper settles every cell
but eleven, which it leaves blank: (4A, 6A), (4A, 7B), (4B, 6A), (4B, 6B), (4B, 7A), (4D, 4B),
(6A, 6C), (6B, 6C), (6B, 7B), (7A, 6C), (7A, 7B). Completing the classification means deciding
these cells (the orbit half of the question is settled), and `main` asserts an answer for each.
The normal forms 1A, 2A, 3A, 4C and 5A occur in no blank cell and are not defined here.

The paper gives no answer for the blank cells; the answers in `main` rest on these arguments.
Containment holds for (4A, 7B), (7A, 6C) and (7A, 7B), by families with `t ≠ 0` and `t → 0`:
`7B(x1 + x2, x3 + t x4, -x1, 2 x3 + t x4) = 4A + t (x1 x2 x4 + x2² x4)`,
`6C((x3 + i x4)/(2t), x1 + t (x3 - i x4), x2 - (x3 + i x4)/(2t), x1)
  = 7A + (t/2) (x3 + i x4) (x3 - i x4)²` and
`7B(x1, x2, t (x3 - i x4), (x3 + i x4)/t) = 7A + t³ (x3 - i x4)³`.
The other eight fail by closed conditions that hold on the orbit of the column but not at the
row: having a linear factor (6A, 6B and 7A have one, 4A and 4B are irreducible); being singular
along a line (6C and 7B are, while the singular locus of 6A is a smooth conic and that of 6B a
smooth conic and a point); and, for (4D, 4B), the vanishing of the Aronhold invariant `S` of the
ternary cubic `f(x1, x2, x3, 0)`, which holds on the orbit of 4B because the cuspidal cubic lies
in the nullcone, while `S(x1 x2 x3) ≠ 0`.

`InOrbitClosure` tests polynomial functions of all coefficients, not only the 20 coefficients of
a cubic form. This changes nothing: a coefficient of a non-cubic monomial vanishes on the orbit,
hence at every point of the closure, so the closure lies in the space of cubic forms and is the
Zariski closure there.

Correction: the previously merged `main` was the paper's Lemma 4.1 (sub-elim-sub), a helper
lemma on elimination ideals that the paper proves in Section 4.1; it mentioned no cubic form,
orbit or orbit closure, so its proof left the open classification untouched. `main` now states
the eleven blank cells of Table 2, and `specialize` and `keepWithoutZ`, which served only
Lemma 4.1, are removed.
-/

namespace OMA.S_arxiv_2006_11688

open MvPolynomial

/-- `g ∈ GL(4, ℂ)` acts on polynomials in `x1, ..., x4` by substituting `∑ j, g_ij x_j` for
`x_i`, so `act g v = v ∘ g`. -/
noncomputable def act (g : GL (Fin 4) ℂ) (f : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  bind₁ (fun i => ∑ j, C ((g : Matrix (Fin 4) (Fin 4) ℂ) i j) * X j) f

/-- `w` lies in the orbit closure of `v`: every polynomial function of the coefficients that
vanishes on the orbit `{act g v | g ∈ GL(4, ℂ)}` vanishes at `w` (Zariski closure). -/
def InOrbitClosure (w v : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ P : MvPolynomial (Fin 4 →₀ ℕ) ℂ,
    (∀ g : GL (Fin 4) ℂ, eval (fun m => (act g v).coeff m) P = 0) →
      eval (fun m => w.coeff m) P = 0

/-- Normal form 4A of Table 1: `x2² x3 - x1³ - x1² x3`. -/
noncomputable def nf4A : MvPolynomial (Fin 4) ℂ := X 1 ^ 2 * X 2 - X 0 ^ 3 - X 0 ^ 2 * X 2

/-- Normal form 4B of Table 1: `x2² x3 - x1³`. -/
noncomputable def nf4B : MvPolynomial (Fin 4) ℂ := X 1 ^ 2 * X 2 - X 0 ^ 3

/-- Normal form 4D of Table 1: `x1 x2 x3`. -/
noncomputable def nf4D : MvPolynomial (Fin 4) ℂ := X 0 * X 1 * X 2

/-- Normal form 6A of Table 1: `x1 (x1² + x2² + x3² + x4²)`. -/
noncomputable def nf6A : MvPolynomial (Fin 4) ℂ := X 0 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2)

/-- Normal form 6B of Table 1: `x1 (x2² + x3² + x4²)`. -/
noncomputable def nf6B : MvPolynomial (Fin 4) ℂ := X 0 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2)

/-- Normal form 6C of Table 1: `x1 x2² + x3 x4²`. -/
noncomputable def nf6C : MvPolynomial (Fin 4) ℂ := X 0 * X 1 ^ 2 + X 2 * X 3 ^ 2

/-- Normal form 7A of Table 1: `x1 (x1 x2 + x3² + x4²)`. -/
noncomputable def nf7A : MvPolynomial (Fin 4) ℂ := X 0 * (X 0 * X 1 + X 2 ^ 2 + X 3 ^ 2)

/-- Normal form 7B of Table 1: `x1² x2 + x1 x3 x4 + x3³`. -/
noncomputable def nf7B : MvPolynomial (Fin 4) ℂ := X 0 ^ 2 * X 1 + X 0 * X 2 * X 3 + X 2 ^ 3

/-- The eleven cells left blank in Table 2, in row order. Cell (row, column) has a check mark
exactly when `InOrbitClosure row column`. -/
theorem main :
    ¬ InOrbitClosure nf4A nf6A ∧ InOrbitClosure nf4A nf7B ∧
    ¬ InOrbitClosure nf4B nf6A ∧ ¬ InOrbitClosure nf4B nf6B ∧ ¬ InOrbitClosure nf4B nf7A ∧
    ¬ InOrbitClosure nf4D nf4B ∧
    ¬ InOrbitClosure nf6A nf6C ∧
    ¬ InOrbitClosure nf6B nf6C ∧ ¬ InOrbitClosure nf6B nf7B ∧
    InOrbitClosure nf7A nf6C ∧ InOrbitClosure nf7A nf7B := by
  sorry

end OMA.S_arxiv_2006_11688

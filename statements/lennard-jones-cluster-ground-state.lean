import Mathlib

/-!
# Global minimum of the 13-atom Lennard–Jones cluster

Source: M. R. Hoare and P. Pal, Statics and Stability of Small Cluster Nuclei, Nature Physical
Science 230 (1971) 5–8, https://doi.org/10.1038/physci230005a0
Problem page: https://lefttosolve.com/p/lennard-jones-cluster-ground-state (community proposal)
Credit: @happyc0der

The problem, as the site states it:

  Consider N = 13 distinct points x_1, …, x_13 in ℝ³. For i ≠ j put r_ij = ‖x_i − x_j‖₂. In units
  where the Lennard–Jones length and energy parameters both equal one, the energy of the free
  cluster is E(x_1, …, x_13) = 4 ∑_{1 ≤ i < j ≤ 13} (r_ij^(−12) − r_ij^(−6)).
  Question. Is the global minimum of E attained by the relaxed icosahedral cluster (one central
  point and twelve points near the vertices of a regular icosahedron), with putative minimum
  energy ≈ −44.326801? A solution must give a lower bound valid for every configuration that
  matches the energy of an exhibited configuration (or exhibit a configuration of lower energy).

Modelling choices.

* A configuration is `x : Fin 13 → EuclideanSpace ℝ (Fin 3)`, and `dist (x i) (x j)` is the
  Euclidean distance r_ij. Distinct points means `Function.Injective x`. The hypothesis is needed
  in Lean, where `0⁻¹ = 0`: two coincident points would otherwise contribute a finite value
  instead of +∞.
* `energy x = 4 * ∑ i, ∑ j ∈ Finset.Ioi i, ((r_ij ^ 12)⁻¹ - (r_ij ^ 6)⁻¹)`, the sum over unordered
  pairs i < j (the shape of the merged statement lennard-jones-cluster-minimal-pair-distance). It
  is written for any number of points; only 13 is used.
* `vertex` lists the twelve points (0, ±1, ±φ), (±1, ±φ, 0), (±φ, 0, ±1), where φ = (1 + √5)/2 is
  Mathlib's `Real.goldenRatio`: the vertices of a regular icosahedron centred at the origin, with
  edge 2 and circumradius √(1 + φ²) (the same list as the merged statement
  heisenberg-icosahedron-single-metamagnetic-transition). `icoCluster c` is the origin (index 0)
  followed by the points `c • vertex i`: one central point and a regular icosahedron of edge 2c
  around it.
* Relaxed. The icosahedral group I_h (order 120) acts on labelled configurations of this shape and
  leaves E invariant, so relaxing (gradient flow) from a centred regular icosahedron keeps the full
  I_h symmetry, and a configuration with that symmetry is `icoCluster c` for some c: the centre is
  the only fixed point of I_h, each outer point lies on its own fivefold axis, and the group
  permutes the outer points transitively, so they share one scale. For c > 0,
  E(icoCluster c) = 4 (A c^(−12) − B c^(−6)), where A, B > 0 are the sums of r_ij^(−12) and
  r_ij^(−6) at c = 1. So the relaxed cluster is `icoCluster c*` with c*^6 = 2A/B, the unique
  minimiser of E along the family, and its energy is −B²/A. Numerically c* ≈ 0.5687560
  (circumradius ≈ 1.0818383, edge ≈ 1.1375121) and −B²/A ≈ −44.3268014, the quoted putative
  minimum. This is the 13-atom entry of the Cambridge Cluster Database (point group I_h, energy
  −44.326801): the sorted lists of the 78 pair distances of its coordinates and of `icoCluster c*`
  agree to within 3·10^(−6).
* `main` says: some icosahedral cluster `icoCluster c` with c > 0 has energy at most that of every
  configuration of 13 distinct points. This is the source's claim. If c works, then
  E(icoCluster c*) ≤ E(icoCluster c) ≤ E(y) for every configuration y, so the relaxed cluster
  attains the global minimum (and c = c*, by uniqueness of the minimiser along the family);
  conversely c = c* works. Equivalently, −B²/A ≤ E(y) for every configuration y: the lower bound
  that the source asks for.
* Direction: `main` asserts the expected answer, yes. Its negation says that for every c > 0, in
  particular for c*, some configuration of 13 distinct points has lower energy than
  `icoCluster c`; so a disproof of `main` exhibits a configuration of lower energy and answers no.
* Not part of `main`: the number −44.326801, which the source gives with ≈ as the putative minimum
  (it is a property of the icosahedral cluster, checked numerically as above, not part of the open
  claim), and uniqueness of the minimiser, which the question does not ask about.

Status: open. Global optimality of a Lennard–Jones cluster is certified only for at most 7 atoms
(5 and 6 atoms by Kuznetsov and Sahinidis, J. Global Optim. 2025; 7 atoms in 2026 preprints such
as arXiv:2611.09925). The 8-atom case is a separate open problem on the site.
-/

namespace OMA.S_lennard_jones_cluster_ground_state

open scoped goldenRatio

/-- The twelve vertices `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)` of a regular icosahedron
centred at the origin, with edge length `2`; `φ` is Mathlib's golden ratio `Real.goldenRatio`. -/
noncomputable def vertex : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 1, φ], !₂[0, 1, -φ], !₂[0, -1, φ], !₂[0, -1, -φ],
    !₂[1, φ, 0], !₂[1, -φ, 0], !₂[-1, φ, 0], !₂[-1, -φ, 0],
    !₂[φ, 0, 1], !₂[φ, 0, -1], !₂[-φ, 0, 1], !₂[-φ, 0, -1]]

/-- The centred icosahedral cluster at scale `c`: the origin (index `0`) and the twelve points
`c • vertex i`, a regular icosahedron of edge `2 c` around it. -/
noncomputable def icoCluster (c : ℝ) : Fin 13 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons 0 (fun i => c • vertex i)

/-- The Lennard–Jones energy `4 ∑_{i < j} (r_ij^(-12) - r_ij^(-6))` with `r_ij = ‖x i - x j‖`. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * ∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j) ^ 12)⁻¹ - (dist (x i) (x j) ^ 6)⁻¹)

/-- The relaxed icosahedral cluster attains the global minimum of the 13-point Lennard–Jones
energy: some centred regular icosahedral cluster has energy at most that of every configuration
of 13 distinct points of `ℝ³`. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ y : Fin 13 → EuclideanSpace ℝ (Fin 3), Function.Injective y →
    energy (icoCluster c) ≤ energy y := by
  sorry

end OMA.S_lennard_jones_cluster_ground_state

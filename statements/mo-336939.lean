import Mathlib

/-!
# Minimal resolutions of du Val singularities of types D and E covered by affine planes

Source: MathOverflow question 336939, Locally affine varieties and du Val singularities,
asked by Christopher Beem. https://mathoverflow.net/questions/336939

The asker works over the complex numbers. He considers smooth varieties that have an atlas of
open affines each of which is a copy of affine space itself, i.e. varieties locally isomorphic
to affine space. The specific question, closely quoted: the minimal resolutions of A-type du
Val singularities can be seen to be locally affine in this sense, since blowing up the
singularity provides exactly such an atlas of affine-plane patches. It appears to me that the
same is true of (minimal resolutions of) the D-type (and possibly E-type) singularities as
well, though this is not provided for you automatically by doing a textbook blow-up to realize
the minimal resolutions. My specific question is whether such an atlas for resolutions of du
Val singularities is a standard thing, or if this claim is somehow obvious (or, alternatively,
if the claim is obviously false indicating an error on my part). In a comment on the only
answer the asker adds that the phenomenon he is interested in is a cover by actual copies of
the affine plane, not by other smooth affine surfaces.

What `main` asserts: the positive answer that the asker conjectures, for every type in
question. For every `n ≥ 4` the minimal resolution of the type `D_n` surface
`x^2 + y^2 z + z^(n-1) = 0`, and the minimal resolutions of the type `E_6`, `E_7`, `E_8`
surfaces `x^2 + y^3 + z^4 = 0`, `x^2 + y^3 + y z^3 = 0`, `x^2 + y^3 + z^5 = 0` in affine
3-space over the complex numbers, each have a Zariski open cover by open subschemes that are
isomorphic over the complex numbers to the affine plane. A disproof of `main` shows that for
at least one of these types the minimal resolution has no such cover, i.e. it answers the
question in the negative for that type. Whether the claim is standard or obvious is not a
mathematical statement; `main` states the claim itself.

Modelling choices.
* A du Val singularity of type `D_n` or `E_k` is given by its standard normal form `f`, and
  the surface is the affine scheme `Spec ℂ[x, y, z]/(f)`; in Lean the variables `x, y, z`
  are `X 0, X 1, X 2`. Each of these surfaces is integral with a single singular point, the
  origin, and is the quotient of the plane by a binary dihedral, tetrahedral, octahedral or
  icosahedral group. Type `A` is left out of `main`: the asker treats it as known (the
  minimal resolution of `x^2 + y^2 + z^(n+1) = 0` is toric and is covered by `n + 1` affine
  planes).
* A resolution of `X` is a proper morphism `π : Y ⟶ X` with `Y` smooth over the complex
  numbers (Mathlib's `Smooth`, which for schemes of finite type over the complex numbers means
  nonsingular) that is an isomorphism over a dense open `U` of `X` whose preimage is dense in
  `Y`. This is the encoding of resolutions used in the merged statement mo-102971.
  Properness and smoothness make `Y` a separated scheme of finite type over the complex
  numbers, and the density conditions make `Y` an irreducible surface birational to `X`.
* A minimal resolution is a resolution through which every resolution of `X` factors. This
  universal property is the classical characterization of the minimal resolution of a
  normal surface singularity; the minimal resolution exists and is unique up to unique
  isomorphism over `X`.
* `main` uses the existential form: some minimal resolution is covered by affine planes. By
  existence and uniqueness of the minimal resolution this says exactly that the minimal
  resolution is covered, and it means that a proof of `main` has to exhibit a genuine
  minimal resolution.
* Covered by affine planes: every point of the scheme `Y` lies in an open subscheme `U`
  together with an isomorphism from `U` to `Spec ℂ[s, t]` that is compatible with the
  structure morphisms to `Spec ℂ`. Asking this for all scheme points is the same as asking
  it for the closed points, because every point of a scheme of finite type over a field
  specializes to a closed point and open sets are stable under generization.
* Not formalized: the asker's general question, which asks whether this class of varieties
  has a name; that is a terminology request. In the literature such varieties are said to
  be of class `A_0` (Gromov) or A-covered (Arzhantsev, Perepechko, Süss); see Arzhantsev,
  Kaliman, Zaidenberg, Varieties covered by affine spaces, uniformly rational varieties and
  their cones, Adv. Math. 437 (2024), article 109449, arXiv:2304.08608.

Status in the source: the question has no accepted answer. Its only answer points to a
chapter of the unpublished PhD thesis of Rebecca Leng (a student of Miles Reid), which for
type `D` constructs an affine open cover of the minimal resolution `G-Hilb(A^2)` by smooth
surfaces in affine 4-space, two of which contain open subsets of the affine plane. The asker
replied that this is a cover by smooth affine varieties and not by copies of the affine plane.
-/

namespace OMA.S_mo_336939

open AlgebraicGeometry CategoryTheory

/-- The coordinate ring `ℂ[x, y, z]/(f)` of the affine surface `f = 0` in affine 3-space over
the complex numbers. -/
abbrev SurfaceRing (f : MvPolynomial (Fin 3) ℂ) : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {f}

/-- The affine surface `f = 0` in affine 3-space over the complex numbers, as a scheme. -/
noncomputable abbrev surface (f : MvPolynomial (Fin 3) ℂ) : Scheme :=
  Spec (CommRingCat.of (SurfaceRing f))

/-- The structure morphism of the surface `f = 0` to `Spec ℂ`. -/
noncomputable def surfaceStruct (f : MvPolynomial (Fin 3) ℂ) :
    surface f ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (SurfaceRing f)))

/-- `π : Y ⟶ X` is a resolution of the scheme `X` over the complex numbers (structure
morphism `sX`): `Y` is smooth over `Spec ℂ`, `π` is proper, and `π` is an isomorphism over a
dense open subset `U` of `X` whose preimage is dense in `Y`. -/
def IsResolution {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (π : Y ⟶ X) : Prop :=
  Smooth (π ≫ sX) ∧ IsProper π ∧
    ∃ U : X.Opens, Dense (U : Set X) ∧ Dense ((π ⁻¹ᵁ U : Y.Opens) : Set Y) ∧ IsIso (π ∣_ U)

/-- `π : Y ⟶ X` is a minimal resolution: a resolution through which every resolution of `X`
factors. -/
def IsMinimalResolution {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (π : Y ⟶ X) :
    Prop :=
  IsResolution sX π ∧
    ∀ (Y' : Scheme) (π' : Y' ⟶ X), IsResolution sX π' → ∃ g : Y' ⟶ Y, g ≫ π = π'

/-- The affine plane `Spec ℂ[s, t]` over the complex numbers. -/
noncomputable abbrev affinePlane : Scheme :=
  Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))

/-- The structure morphism of the affine plane to `Spec ℂ`. -/
noncomputable def affinePlaneStruct : affinePlane ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)))

/-- The scheme `Y` over the complex numbers (structure morphism `sY`) is covered by Zariski
open subschemes isomorphic over `ℂ` to the affine plane: every point lies in an open
subscheme `U` with an isomorphism `U ≅ Spec ℂ[s, t]` compatible with the structure morphisms
to `Spec ℂ`. -/
def IsCoveredByAffinePlanes {Y : Scheme} (sY : Y ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∀ p : Y, ∃ U : Y.Opens, p ∈ U ∧
    ∃ e : U.toScheme ≅ affinePlane, e.hom ≫ affinePlaneStruct = U.ι ≫ sY

/-- The surface `f = 0` has a minimal resolution that is covered by affine planes. For the
normal surfaces in `main`, whose minimal resolution exists and is unique up to isomorphism
over the surface, this says that the minimal resolution of `f = 0` is covered by affine
planes. -/
def HasMinimalResolutionCoveredByPlanes (f : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ (Y : Scheme) (π : Y ⟶ surface f),
    IsMinimalResolution (surfaceStruct f) π ∧ IsCoveredByAffinePlanes (π ≫ surfaceStruct f)

open MvPolynomial in
/-- The minimal resolutions of the du Val surfaces of type `D_n` (every `n ≥ 4`), `E_6`,
`E_7` and `E_8`, given by their standard normal forms in the variables `x = X 0`, `y = X 1`,
`z = X 2`, are covered by Zariski open subschemes isomorphic over `ℂ` to the affine plane.
This is the positive answer conjectured by the asker (firmly for type `D`, tentatively for
type `E`). -/
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      HasMinimalResolutionCoveredByPlanes (X 0 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ (n - 1))) ∧
    HasMinimalResolutionCoveredByPlanes (X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 4) ∧
    HasMinimalResolutionCoveredByPlanes (X 0 ^ 2 + X 1 ^ 3 + X 1 * X 2 ^ 3) ∧
    HasMinimalResolutionCoveredByPlanes (X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5) := by
  sorry

end OMA.S_mo_336939

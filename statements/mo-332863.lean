import Mathlib

/-!
# Varieties not injecting into liftable ones

Source: https://mathoverflow.net/questions/332863 (asked 30 May 2019; no answers)

The question, verbatim apart from typesetting:

  I give you a finite field F. Can you give me an example of a geometrically connected smooth
  proper F-scheme X such that there is no monomorphism (in the category of F-schemes)
  X → X' such that there is a smooth W(F)-scheme whose special fiber is X'?

Here p is the characteristic of F and W(F) is the ring of p-typical Witt vectors of F, a
complete discrete valuation ring with maximal ideal p W(F) and residue field F. The title of
the question, Varieties not injecting into liftable ones, calls the target X' a liftable
variety; in particular X' is separated.

The only comment on the question says that this is probably not known. As a candidate it
suggests a characteristic p version of Hironaka's non-projective example (blow up the
F_p-rational lines of P^3 in different orders on different opens), which should be
non-projective and non-liftable, but adds that it is unclear why such an X should not embed in
something liftable.

Direction. `main` asserts the positive answer for every finite field: for every prime p and
every finite field F of characteristic p there is a geometrically connected smooth proper
F-scheme X such that no separated F-scheme X' that receives a monomorphism of F-schemes from X
is isomorphic to the special fiber of a smooth W(F)-scheme. A proof of `¬ main` would produce a
finite field F over which every geometrically connected smooth proper F-scheme admits such a
monomorphism, which answers the question negatively for that F.

Modelling choices.
* F-schemes are the objects of `Over (Spec F)` and W(F)-schemes those of `Over (Spec W(F))`.
  Smooth, proper, separated and geometrically connected are Mathlib's `Smooth` (locally of
  finite presentation and formally smooth), `IsProper` (separated, universally closed, locally
  of finite type), `IsSeparated` and `GeometricallyConnected` (every base change to a field is
  connected, in particular nonempty), applied to the structure morphism.
* The special fiber of a W(F)-scheme 𝔛 is the base change 𝔛 ×_{Spec W(F)} Spec F along the
  morphism Spec F → Spec W(F) induced by `WittVector.constantCoeff : W(F) →+* F`, the zeroth
  Witt coordinate. This ring map is reduction modulo p: it is surjective with kernel p W(F)
  (`WittVector.ker_constantCoeff`). The special fiber is an F-scheme through the second
  projection (`Over.pullback`).
* The monomorphism is a monomorphism in `Over (Spec F)`, the category of F-schemes, as in the
  source. This is the same as asking that the underlying morphism of schemes be a monomorphism
  (`Over.mono_of_mono_left`, `Over.mono_left_of_mono`). Since X is proper and X' is separated,
  such a monomorphism is proper, hence a closed immersion, which matches the word embed in the
  comment.
* X' is a separated F-scheme (`IsSeparated X'.hom`), because the title calls it a liftable
  variety. Asking more of X' would not change the question: X' is locally of finite type, being
  isomorphic to the special fiber of a smooth W(F)-scheme 𝔛, and X' may be replaced by a
  quasi-compact open subscheme containing the image of X, or by the connected component
  containing that image (smooth and connected, hence integral), and 𝔛 by an open subscheme with
  that special fiber. So adding finite type or integrality of X' gives an equivalent statement.
* The lift 𝔛 is any smooth W(F)-scheme, as in the source. Requiring 𝔛 to be separated as well
  would give a weaker statement, implied by `main`, since the special fiber of a separated
  W(F)-scheme is separated.
* The phrase whose special fiber is X' is read as an isomorphism of F-schemes between the
  special fiber and X', in `Over (Spec F)`. Asking only for an isomorphism of schemes gives an
  equivalent question: replace X' by its connected component containing the image of the
  connected X (it is open, as X' is locally noetherian) and 𝔛 by an open subscheme whose
  special fiber is that component; on a connected scheme two F-structures differ by an
  automorphism of the finite field F, and twisting by the automorphism of W(F) that it induces
  turns the isomorphism of schemes into one of F-schemes.
* F ranges over finite fields in `Type` and all schemes lie in `Scheme.{0}`. This loses
  nothing: a monomorphism from the quasi-compact X into the special fiber of a smooth 𝔛
  factors through the special fiber of a quasi-compact open subscheme of 𝔛, which as a
  W(F)-scheme is isomorphic to one in `Scheme.{0}`; and geometric connectedness over F can be
  tested over an algebraic closure of F, a field in `Type`.

Why X' is required to be separated. Without this condition the question would have a negative
answer over every finite field, for a reason that has nothing to do with the open problem: every
smooth separated F-scheme of finite type, in particular every smooth proper X, admits a closed
immersion into T ×_Z F, where T is a smooth scheme of finite type over Z glued from finitely
many open pieces of the form A^a × G_m^b (a toric prevariety, in general not separated), and
T ×_Z W(F) is a smooth W(F)-scheme with special fiber T ×_Z F. Sketch: as X is regular and
separated, the complement of each member of a finite affine open cover of X is the support of
an effective Cartier divisor, so X has an ample family of line bundles L_1, ..., L_n; the
attached G_m^n-torsor over X is quasi-affine and embeds equivariantly as a closed subscheme of a
union U of coordinate open subsets of an affine space on which G_m^n acts freely through
characters; take T = U/G_m^n. Compare Wlodarczyk, J. Algebraic Geom. 2 (1993), and Hausen,
Canad. J. Math. 54 (2002).

Remarks, not used in the statement. Spec F is not a witness, being the special fiber of
Spec W(F). No projective X is a witness: a closed immersion X → P^N_F is a monomorphism of
F-schemes, and P^N_F is the special fiber of the smooth W(F)-scheme P^N_{W(F)}. Since smooth
proper curves and surfaces over a field are projective, a witness is a non-projective variety
of dimension at least 3. Over algebraically closed fields, Wlodarczyk and Hausen showed that a
smooth variety in which any two points lie in a common affine open subset is a closed
subvariety of a smooth separated toric variety; if this also holds over finite fields, then a
witness must contain two points lying in no common affine open subset, since smooth separated
toric varieties are defined and smooth over Z.
-/

namespace OMA.S_mo_332863

open AlgebraicGeometry CategoryTheory Limits

/-- The reduction morphism Spec F → Spec W(F), induced by the ring map W(F) → F that sends a
Witt vector to its zeroth coordinate. -/
noncomputable def reductionMap (p : ℕ) [Fact p.Prime] (F : Type) [CommRing F] :
    Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (WittVector p F)) :=
  Spec.map (CommRingCat.ofHom (WittVector.constantCoeff (p := p) (R := F)))

/-- The special fiber 𝔛 ×_{Spec W(F)} Spec F of a W(F)-scheme 𝔛, as an F-scheme: the base
change of 𝔛 along `reductionMap`, with the second projection as structure morphism. -/
noncomputable def specialFiber (p : ℕ) [Fact p.Prime] (F : Type) [CommRing F]
    (𝔛 : Over (Spec (CommRingCat.of (WittVector p F)))) : Over (Spec (CommRingCat.of F)) :=
  (Over.pullback (reductionMap p F)).obj 𝔛

/-- For every prime p and every finite field F of characteristic p there is a smooth, proper,
geometrically connected F-scheme X such that, for every separated F-scheme X' and every
monomorphism of F-schemes X ⟶ X', the F-scheme X' is not isomorphic (as an F-scheme) to the
special fiber of any smooth W(F)-scheme. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p],
    ∃ X : Over (Spec (CommRingCat.of F)),
      Smooth X.hom ∧ IsProper X.hom ∧ GeometricallyConnected X.hom ∧
      ∀ (X' : Over (Spec (CommRingCat.of F))) (ι : X ⟶ X'), Mono ι → IsSeparated X'.hom →
        ¬ ∃ 𝔛 : Over (Spec (CommRingCat.of (WittVector p F))),
            Smooth 𝔛.hom ∧ Nonempty (specialFiber p F 𝔛 ≅ X') := by
  sorry

end OMA.S_mo_332863

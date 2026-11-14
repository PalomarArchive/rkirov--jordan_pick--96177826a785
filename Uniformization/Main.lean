/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Mathlib
public import Uniformization.Surface.HomTrivialUniformizer
public import Uniformization.Surface.PhiVortex

@[expose] public section

/-!
# Uniformization theorem for Riemann surfaces (Hubbard Theorem 1.1.2)

Two lean-eval targets (submitter Junyan Xu), stated exactly as in
`LeanEval/Geometry/Uniformization.lean` after lean-eval PR #473:

* `uniformization_key` — a connected, noncompact, second countable, **simply
  connected** Riemann surface is biholomorphic to an open subset of `ℂ`.
  This is the "key step" problem added by PR #473: per its manifest note, it
  "just needs to be combined with the Riemann mapping theorem and Radó's
  theorem to yield a full proof" of `uniformization`. Source: Anghel–Stan,
  *Uniformization of Riemann surfaces revisited*, arXiv:2008.12189.
  **Proved, sorry-free.**

* `uniformization` — a connected, noncompact, second countable Riemann surface
  with `H¹(X, ℝ) = 0` (written `Subsingleton (Hom(π₁ X, ℝ))`) is biholomorphic
  to either `ℂ` or the upper half plane.
  <https://lean-lang.org/eval/problems/uniformization/>.
  Proved without simple connectivity, and without freeness of `π₁`: the whole chain
  (pieces → Riemann maps → Montel limit → packaging → dichotomy) runs under the weaker
  `HomTrivialSpace X` (`Uniformization/Surface/HomTrivialUniformizer.lean`).  Hom-triviality
  reaches the pieces through the end-collapse retraction (`exists_homTrivial_piece`); the
  Riemann mapping theorem holds for hom-trivial domains (log and square-root branches only,
  `Complex.exists_bijOn_unitBall_map_eq_zero_of_homTrivial`); and the modulus map
  `φ = e^{−G−iG*}` on a hom-trivial piece comes from the unit vortex, which turns the
  `S¹`-valued monodromy of `φ` into an `ℝ`-valued homomorphism on `π₁`, killed by
  hom-triviality (`exists_phi_of_green_of_homTrivial`, `Surface/PhiVortex.lean`).
  **Proved, sorry-free.**

Second countability is a hypothesis in both (the harness hands it to us)
precisely to avoid overlap with Radó's theorem (`rado_riemannSurface`, proved
in `Rado/`), which supplies it in general.
-/

namespace LeanEval.Geometry

noncomputable abbrev mℂ := modelWithCornersSelf ℂ ℂ

open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
variable [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

omit [SecondCountableTopology X] in
/-- The modulus-map input of the hom-trivial chain (`Uniformization.PhiProvider`): the modulus
map on a hom-trivial piece, `Uniformization.exists_phi_of_green_of_homTrivial`
(`Surface/PhiVortex.lean`). -/
theorem phiProvider : Uniformization.PhiProvider X :=
  fun _ _ _ => Uniformization.exists_phi_of_green_of_homTrivial

/-- **The key step** (Anghel–Stan): simple connectivity gives `HomTrivialSpace X`, and the
hom-trivial chain packages a global injective holomorphic map into `X ≃ₘ D ⊆ ℂ`. -/
theorem uniformization_key (hX : ¬ CompactSpace X) [SimplyConnectedSpace X] :
    ∃ D : TopologicalSpace.Opens ℂ, Nonempty (X ≃ₘ⟮mℂ, mℂ⟯ D) :=
  Uniformization.exists_diffeomorph_opens_of_homTrivial phiProvider
    homTrivialSpace_of_simplyConnected hX

/-- **Uniformization (Hubbard Theorem 1.1.2)**, from `H¹(X, ℝ) = 0`.

The hypothesis is turned into `HomTrivialSpace X` by basepoint change
(`homTrivialSpace_of_subsingleton_of_manifold`), and the hom-trivial chain of
`Uniformization/Surface/HomTrivialUniformizer.lean` runs: hom-trivial regular pieces
(`exists_homTrivial_piece`), each biholomorphic to the unit ball (`phiProvider` + the
hom-trivial Riemann mapping theorem), the Montel/exhaustion limit, packaging into `X ≃ₘ D ⊆ ℂ`,
and the dichotomy `D = ℂ` or `D ≅ 𝔻 ≅ ℍ` (hom-trivial Riemann mapping theorem on `D`). -/
theorem uniformization (hX : ¬ CompactSpace X) (x : X)
    [Subsingleton <| Additive (FundamentalGroup X x) →+ ℝ] :
    Nonempty (X ≃ₘ⟮mℂ, mℂ⟯ ℂ) ∨ Nonempty (X ≃ₘ⟮mℂ, mℂ⟯ UpperHalfPlane) := by
  exact Uniformization.uniformization_of_subsingleton phiProvider x hX

end LeanEval.Geometry

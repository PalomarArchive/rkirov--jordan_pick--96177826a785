/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Dichotomy
public import Uniformization.Surface.Fill.HomTrivialFill

@[expose] public section

/-!
# The uniformization chain under hom-triviality

The hypothesis of `LeanEval.Geometry.uniformization` is `Hom(π₁ X, ℝ) = 0`, not simple
connectivity.  This file runs the whole downstream chain (Biholo → Limit → Dichotomy) under
`HomTrivialSpace X` (FullUniformizationPlan.md, step L6), abstracted over the one class-(b)
input, the modulus map `φ` on a hom-trivial piece:

* `PhiProvider X`: the statement of `exists_phi_of_green_of_homTrivial` (`Surface/PhiVortex.lean`),
  quantified over the piece, the pole and the Green's function.
* `exists_biholo_ball_of_homTrivial`: a hom-trivial regular piece is biholomorphic to the unit
  ball (the generic `exists_biholo_ball_of_phi` plus the hom-trivial Riemann mapping theorem on
  the image, with hom-triviality transferred along `V ≃ₜ φ '' V`).
* `exists_uniformizer_of_homTrivial`: the Montel/exhaustion limit
  (`exists_uniformizer_of_pieces`) fed by `exists_homTrivial_piece`.
* `exists_diffeomorph_opens_of_homTrivial`: the hom-trivial key step, `X ≃ₘ D ⊆ ℂ`.
* `uniformization_of_homTrivial`, `uniformization_of_subsingleton`: the dichotomy `ℂ` or `ℍ`,
  via `dichotomy_of_diffeo_opens_of_homTrivial`; the latter takes the harness hypothesis at a
  single basepoint.
-/

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff UpperHalfPlane

namespace Uniformization

open Rado

/-- **The modulus map on a hom-trivial piece**, as a hypothesis: the statement of
`exists_phi_of_green_of_homTrivial` (`Surface/PhiVortex.lean`).  For a connected open `U` with
hom-trivial loops, missing some point of `X`, and a Green's function `G` of `U` with pole `x₀`,
there is a holomorphic `φ` on `U` with `‖φ‖ = e^{−G}` away from `x₀` and a simple zero at `x₀`.

Once that theorem is available, `PhiProvider X` is
`fun _ _ _ => exists_phi_of_green_of_homTrivial`. -/
def PhiProvider (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] : Prop :=
  ∀ ⦃U : Set X⦄ ⦃x₀ : X⦄ ⦃G : X → ℝ⦄, IsOpen U → x₀ ∈ U → IsGreenFunction U x₀ G →
    IsConnected U → HomTrivialLoops U → (∃ b, b ∉ U) →
    ∃ φ : X → ℂ, HolomorphicOn φ U ∧ φ x₀ = 0 ∧
      (∀ x ∈ U \ {x₀}, ‖φ x‖ = Real.exp (-G x)) ∧
      ∃ e ∈ riemannAtlas X, x₀ ∈ e.source ∧ e x₀ = 0 ∧
        deriv (φ ∘ e.symm) 0 ≠ 0

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- **Every hom-trivial regular piece is biholomorphic to the unit ball** (Anghel–Stan
Theorems 10 and 11, with `HomTrivialLoops V` in place of simple connectivity), given the
modulus map `hphi`.  The point of `X` missing from `V` that `hphi` asks for is any frontier
point. -/
theorem exists_biholo_ball_of_homTrivial [T2Space X] (hphi : PhiProvider X)
    {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V)
    (hVcl : IsCompact (closure V)) (hVht : HomTrivialLoops V)
    (hfr : (frontier V).Nonempty)
    (hreg : ∀ ξ ∈ frontier V, ExteriorDiskAt V ξ)
    {x₀ : X} (hx₀ : x₀ ∈ V) :
    ∃ φ : X → ℂ, HolomorphicOn φ V ∧ BijOn φ V (ball (0 : ℂ) 1) ∧ φ x₀ = 0 := by
  obtain ⟨G, hG⟩ :=
    exists_green_function hVo hVcl hVconn.isPreconnected hfr hreg hx₀
  have hb : ∃ b, b ∉ V := by
    obtain ⟨ξ, hξ⟩ := hfr
    exact ⟨ξ, (hVo.frontier_eq ▸ hξ).2⟩
  obtain ⟨φ₀, hφ₀holo, hφ₀0, hφ₀mod, -⟩ := hphi hVo hx₀ hG hVconn hVht hb
  refine exists_biholo_ball_of_phi hVo hVconn hVcl hx₀ hG hφ₀holo hφ₀0 hφ₀mod ?_
  rintro hU₀open hU₀conn hU₀ne hzeroU₀ ⟨hom⟩
  exact Complex.exists_bijOn_unitBall_map_eq_zero_of_homTrivial hU₀open
    (hVht.of_homeomorph hom) hU₀conn hU₀ne hzeroU₀

variable [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]

/-- **Existence of a global injective holomorphic function** on a noncompact connected
hom-trivial surface, given the modulus map `hphi`: the Montel/exhaustion limit over
hom-trivial pieces. -/
theorem exists_uniformizer_of_homTrivial (hphi : PhiProvider X) (hX : HomTrivialSpace X)
    (hnc : ¬ CompactSpace X) :
    ∃ ψ : X → ℂ, HolomorphicOn ψ univ ∧ Function.Injective ψ :=
  exists_uniformizer_of_pieces HomTrivialLoops
    (fun hK _ hx => exists_homTrivial_piece hX hnc hK hx)
    (fun hVo hVconn hVcl hVht hfr hreg _ hx₀ =>
      exists_biholo_ball_of_homTrivial hphi hVo hVconn hVcl hVht hfr hreg hx₀)

/-- **The key step under hom-triviality**: a noncompact connected hom-trivial surface is
biholomorphic to an open subset of `ℂ`, given the modulus map `hphi`. -/
theorem exists_diffeomorph_opens_of_homTrivial (hphi : PhiProvider X) (hX : HomTrivialSpace X)
    (hnc : ¬ CompactSpace X) :
    ∃ D : Opens ℂ, Nonempty (X ≃ₘ⟮modelWithCornersSelf ℂ ℂ, modelWithCornersSelf ℂ ℂ⟯ D) := by
  obtain ⟨ψ, hψ, hinj⟩ := exists_uniformizer_of_homTrivial hphi hX hnc
  exact exists_diffeomorph_opens_of_injective hψ hinj

/-- **Uniformization for hom-trivial surfaces**, given the modulus map `hphi`: a noncompact,
connected, second countable Riemann surface with `HomTrivialSpace X` is biholomorphic to `ℂ`
or to the upper half plane. -/
theorem uniformization_of_homTrivial (hphi : PhiProvider X) (hX : HomTrivialSpace X)
    (hnc : ¬ CompactSpace X) :
    Nonempty (X ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℍ) :=
  dichotomy_of_diffeo_opens_of_homTrivial hX (exists_diffeomorph_opens_of_homTrivial hphi hX hnc)

/-- `uniformization_of_homTrivial` from the harness hypothesis of
`LeanEval.Geometry.uniformization`, `Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)` at a
single basepoint `x`. -/
theorem uniformization_of_subsingleton (hphi : PhiProvider X) (x : X)
    [Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)] (hnc : ¬ CompactSpace X) :
    Nonempty (X ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℍ) :=
  uniformization_of_homTrivial hphi (homTrivialSpace_of_subsingleton_of_manifold x) hnc

end Uniformization

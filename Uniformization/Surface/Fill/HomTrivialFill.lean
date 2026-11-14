/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill
public import Uniformization.Surface.Fill.HomTrivialEngines

@[expose] public section

/-!
# Hom-trivial regular pieces exhausting a hom-trivial surface

The analogue of `exists_simply_connected_piece` (`Surface/Fill.lean`) under the hypothesis of
`LeanEval.Geometry.uniformization`, `Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)`, in
place of `SimplyConnectedSpace X` (FullUniformizationPlan.md, steps L1–L2).

* `homTrivialSpace_of_subsingleton`: the single-basepoint harness hypothesis gives
  `HomTrivialSpace X` on a path-connected space (basepoint change);
  `homTrivialSpace_of_subsingleton_of_manifold` is the form for a connected Riemann surface.
* `circleLiftsClose_of_homTrivial`: hom-triviality gives `CircleLiftsClose X`, the only ambient
  hypothesis the crossing-parity / end-collapse layer uses.
* Hom-trivial versions of the Fill sites: `isPreconnected_frontier_component_compl_closure_of_homTrivial`,
  `exists_end_collapse_of_rayCollar_of_homTrivial`, `exists_end_collapse_of_homTrivial`,
  `exists_retraction_onto_closure_of_homTrivial`.
* `exists_homTrivial_piece`: every compact subset of a noncompact hom-trivial Riemann surface lies
  in a relatively compact connected open piece with `HomTrivialLoops` and exterior-disk regular
  frontier.  Here the retraction gives `HomTrivialSpace (closure V)` (`homTrivialSpace_of_retract`)
  and the inner-collar push transfers it to `V` (`homTrivialLoops_of_retract_closure`).
-/

open Set Topology
open scoped unitInterval

namespace Uniformization

open Rado

/-! ## Basepoint change -/

/-- **Basepoint change for hom-triviality.**  On a path-connected space, the vanishing of
`Hom(π₁(X, x), ℝ)` at a single basepoint gives `HomTrivialSpace X`. -/
theorem homTrivialSpace_of_subsingleton {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) [Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)] : HomTrivialSpace X := by
  intro a
  refine ⟨fun f g ↦ ?_⟩
  set e : Additive (FundamentalGroup X a) ≃+ Additive (FundamentalGroup X x) :=
    MulEquiv.toAdditive (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected a x) with he
  have hfg : f.comp e.symm.toAddMonoidHom = g.comp e.symm.toAddMonoidHom := Subsingleton.elim _ _
  refine AddMonoidHom.ext fun α ↦ ?_
  have h := DFunLike.congr_fun hfg (e α)
  rwa [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply] at h

/-- **Basepoint change on a connected Riemann surface.** -/
theorem homTrivialSpace_of_subsingleton_of_manifold {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [ConnectedSpace X] (x : X)
    [Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)] : HomTrivialSpace X := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr ‹_›
  exact homTrivialSpace_of_subsingleton x

/-- Hom-triviality of `π₁` makes real lifts of circle phases along loops close up. -/
theorem circleLiftsClose_of_homTrivial {X : Type*} [TopologicalSpace X]
    (hX : HomTrivialSpace X) : CircleLiftsClose X :=
  fun _ hτ _ δ Λ hlift ↦ lift_endpoint_eq_of_homTrivial hX hτ δ Λ hlift

/-! ## The Fill sites under hom-triviality -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **Preconnected frontier of a complement end**, hom-trivial version of
`isPreconnected_frontier_component_compl_closure`. -/
theorem isPreconnected_frontier_component_compl_closure_of_homTrivial [T2Space X]
    (hX : HomTrivialSpace X)
    {V : Set X} (hVo : IsOpen V) (hVcl : IsCompact (closure V)) (hVconn : IsConnected V)
    {f : X → ℝ} {c : ℝ}
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    {x : X} (hx : x ∈ (closure V)ᶜ) :
    IsPreconnected (frontier (connectedComponentIn (closure V)ᶜ x)) :=
  isPreconnected_frontier_component_compl_closure_of_circleLiftsClose
    (circleLiftsClose_of_homTrivial hX) hVo hVcl hVconn hdich hfc hchart hx

/-- **The per-end collapse reduces to a ray-collar supply**, hom-trivial version of
`exists_end_collapse_of_rayCollar`. -/
theorem exists_end_collapse_of_rayCollar_of_homTrivial [T2Space X] [ConnectedSpace X]
    (hX : HomTrivialSpace X) {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V)
    (hVcl : IsCompact (closure V)) {f : X → ℝ} {c : ℝ} {A : Set X} (hAo : IsOpen A)
    (hfrA : frontier V ⊆ A) (hharm : SurfaceHarmonicOn f A)
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ)
    (hA : ∀ γ : ℝ → X, Continuous γ → Function.Periodic γ 1 →
        Set.range γ = frontier (connectedComponentIn (closure V)ᶜ x) →
        Set.InjOn γ (Set.Ico (0 : ℝ) 1) →
        Nonempty (RayCollar X (connectedComponentIn (closure V)ᶜ x)
          (frontier (connectedComponentIn (closure V)ᶜ x)) γ (γ 0))) :
    ∃ h : C(X, X),
      (∀ y ∉ connectedComponentIn (closure V)ᶜ x, h y = y) ∧
      (∀ y ∈ connectedComponentIn (closure V)ᶜ x, h y ∈ closure V) :=
  exists_end_collapse_of_rayCollar_of_circleLiftsClose (circleLiftsClose_of_homTrivial hX) hVo
    hVconn hVcl hAo hfrA hharm hfc hchart hdich hx hA

/-- **The per-end collapse**, hom-trivial version of `exists_end_collapse`. -/
theorem exists_end_collapse_of_homTrivial [T2Space X] [ConnectedSpace X]
    (hX : HomTrivialSpace X)
    {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V) (hVcl : IsCompact (closure V))
    {f : X → ℝ} {c : ℝ} {A : Set X} (hAo : IsOpen A) (hfrA : frontier V ⊆ A)
    (hharm : SurfaceHarmonicOn f A)
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ)
    (hWnc : ¬ IsCompact (connectedComponentIn Vᶜ x)) :
    ∃ h : C(X, X),
      (∀ y ∉ connectedComponentIn (closure V)ᶜ x, h y = y) ∧
      (∀ y ∈ connectedComponentIn (closure V)ᶜ x, h y ∈ closure V) :=
  exists_end_collapse_of_circleLiftsClose (circleLiftsClose_of_homTrivial hX) hVo hVconn hVcl
    hAo hfrA hharm hfc hchart hdich hx hWnc

/-- **The end-collapse retraction onto `closure V`**, hom-trivial version of
`exists_retraction_onto_closure`. -/
theorem exists_retraction_onto_closure_of_homTrivial [T2Space X] [ConnectedSpace X]
    (hX : HomTrivialSpace X) {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V)
    (hVcl : IsCompact (closure V))
    (hVnc : ∀ x ∉ V, ¬ IsCompact (connectedComponentIn Vᶜ x))
    {f : X → ℝ} {c : ℝ} {A : Set X} (hAo : IsOpen A) (hfrA : frontier V ⊆ A)
    (hharm : SurfaceHarmonicOn f A)
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x)) :
    ∃ r : C(X, X), (∀ x, r x ∈ closure V) ∧ (∀ a ∈ closure V, r a = a) :=
  exists_retraction_onto_closure_of_circleLiftsClose (circleLiftsClose_of_homTrivial hX) hVo
    hVconn hVcl hVnc hAo hfrA hharm hfc hchart hdich

/-! ## Hom-trivial regular pieces -/

/-- **Hom-trivial regular pieces** (hom-trivial analogue of `exists_simply_connected_piece`).
Every compact subset of a noncompact Riemann surface with `HomTrivialSpace X` lies in a relatively
compact, connected open set with hom-trivial loops and exterior-disk-regular frontier. -/
theorem exists_homTrivial_piece [T2Space X] [ConnectedSpace X]
    (hX : HomTrivialSpace X) (hnc : ¬ CompactSpace X)
    {K : Set X} (hK : IsCompact K) {x₀ : X} (hx₀ : x₀ ∈ K) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ IsCompact (closure V) ∧ K ⊆ V ∧
      HomTrivialLoops V ∧ (frontier V).Nonempty ∧
      ∀ ξ ∈ frontier V, ExteriorDiskAt V ξ := by
  obtain ⟨V, f, c, A, hVo, hVconn, hVcl, hKV, hVfr, hVnc, hAo, hfrA, hharm,
    hfc, hchart, hdich, hext⟩ := exists_level_piece_regular_frontier hnc hK hx₀
  refine ⟨V, hVo, hVconn, hVcl, hKV, ?_, hVfr, hext⟩
  obtain ⟨r, hrV, hrid⟩ := exists_retraction_onto_closure_of_homTrivial hX hVo hVconn hVcl hVnc
    hAo hfrA hharm hfc hchart hdich
  exact homTrivialLoops_of_retract_closure hVo hVcl hdich hfc hchart hX r hrV hrid

/-- `exists_homTrivial_piece` from the harness hypothesis of `LeanEval.Geometry.uniformization`,
`Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)` at a single basepoint `x`. -/
theorem exists_homTrivial_piece_of_subsingleton [T2Space X] [ConnectedSpace X] (x : X)
    [Subsingleton (Additive (FundamentalGroup X x) →+ ℝ)] (hnc : ¬ CompactSpace X)
    {K : Set X} (hK : IsCompact K) {x₀ : X} (hx₀ : x₀ ∈ K) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ IsCompact (closure V) ∧ K ⊆ V ∧
      HomTrivialLoops V ∧ (frontier V).Nonempty ∧
      ∀ ξ ∈ frontier V, ExteriorDiskAt V ξ :=
  exists_homTrivial_piece (homTrivialSpace_of_subsingleton_of_manifold x) hnc hK hx₀

end Uniformization

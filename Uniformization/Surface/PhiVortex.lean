/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.PhiHomTrivial
public import Uniformization.Surface.Vortex

@[expose] public section

/-!
# The map `φ` under hom-trivial loops, via a unit vortex (plan steps L4/L5)

`exists_phi_of_green_of_homTrivial` produces the global holomorphic `φ` with `‖φ‖ = e^{−G}`
on a connected open piece `U` under `HomTrivialLoops U` (every `ℝ`-valued hom out of `π₁(U)`
vanishes), assuming only that some point lies outside `U`.

## Strategy

Fix a unit vortex `τ : X → S¹` (`exists_unit_vortex_on`): continuous on `U ∖ {x₀}`, of degree one
at `x₀`.  We look for `φ` in the form `φ = e^{−G} · τ · e^{iθ}` (and `φ x₀ = 0`) with `θ : U → ℝ`
*continuous*.  Call a continuous `θ` on an open `V` an *angle branch* if this `φ` is a modulus
branch on `V` (`IsAngleBranch`).

* Angle branches exist near every point: away from `x₀` lift `phase ψ · τ⁻¹` locally to `ℝ`
  (`ψ` a modulus branch); at `x₀` the degree-one condition gives `τ = phase ψ · k` with `k`
  continuous at `x₀`, and we lift `k⁻¹`.
* Two angle branches agreeing at a point agree nearby (rigidity: they differ by a real constant).

So the "étale space" `AngEtale` of pairs `(y, t) ∈ U × ℝ`, topologised by graphs of angle branches,
is a quotient covering of `U` for the translation action of `ℝ` on the second coordinate
(`IsAddQuotientCoveringMap`).  Its monodromy is a hom `π₁(U) → ℝ`
(`IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite`), killed by `HomTrivialLoops U`; so the
lifting criterion gives a global section, i.e. a global continuous angle `θ`, and `φ` follows.
-/

open Set Metric Topology Filter

namespace Uniformization

open Rado

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-! ## Preliminaries -/

/-- The phase of a unit complex number is itself. -/
theorem phase_coe_circle (u : Circle) : phase (u : ℂ) = u := by
  ext1
  rw [coe_phase (Circle.coe_ne_zero u), Circle.norm_coe, Complex.ofReal_one, div_one]

omit [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A circle-valued function continuous on an open set has a continuous real lift near each point. -/
theorem exists_local_circle_lift {σ : X → Circle} {V : Set X} (hVo : IsOpen V)
    (hσ : ContinuousOn σ V) {y : X} (hy : y ∈ V) :
    ∃ W θ, IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧ ContinuousOn θ W ∧
      ∀ z ∈ W, Circle.exp (θ z) = σ z := by
  set w := σ y with hw
  set g : X → ℂ := fun z ↦ ((σ z * w⁻¹ : Circle) : ℂ) with hg_def
  have hg : ContinuousOn g V :=
    continuous_subtype_val.comp_continuousOn (hσ.mul continuousOn_const)
  refine ⟨V ∩ g ⁻¹' Complex.slitPlane, fun z ↦ Complex.arg (g z) + Complex.arg (w : ℂ),
    hg.isOpen_inter_preimage hVo Complex.isOpen_slitPlane, ⟨hy, ?_⟩, inter_subset_left, ?_, ?_⟩
  · show g y ∈ Complex.slitPlane
    simp only [hg_def, ← hw, mul_inv_cancel, Circle.coe_one]
    exact Complex.one_mem_slitPlane
  · intro z hz
    exact ((Complex.continuousAt_arg hz.2).comp_continuousWithinAt
      ((hg z hz.1).mono inter_subset_left)).add continuousWithinAt_const
  · intro z _
    rw [Circle.exp_add, ← phase_def, ← phase_def, hg_def, phase_coe_circle, phase_coe_circle,
      inv_mul_cancel_right]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- No point of a surface is isolated. -/
theorem nhdsNE_neBot_surface (x : X) : (𝓝[≠] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, _root_.mem_closure_iff]
  intro o ho hxo
  obtain ⟨w, hw, hne⟩ := exists_mem_ne_pole (x₀ := x) ho hxo
  exact ⟨w, hw, hne⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Holomorphy transfers along equality on an open set. -/
theorem HolomorphicOn.congr_of_eqOn_open {F₁ F₂ : X → ℂ} {V : Set X} (hVo : IsOpen V)
    (h : HolomorphicOn F₂ V) (heq : EqOn F₁ F₂ V) : HolomorphicOn F₁ V := by
  intro y hy
  have htend : Filter.Tendsto (chartAt ℂ y).symm (𝓝 (chartAt ℂ y y)) (𝓝 y) :=
    ((chartAt ℂ y).symm_map_nhds_eq (mem_chart_source ℂ y)).le
  have hev : F₂ =ᶠ[𝓝 y] F₁ := by
    filter_upwards [hVo.mem_nhds hy] with z hz using (heq hz).symm
  exact (h y hy).congr (hev.comp_tendsto htend)

/-! ## Angle branches -/

variable (G : X → ℝ) (x₀ : X) (τ : X → Circle)

open scoped Classical in
/-- The candidate map `e^{−G} · τ · e^{iθ}`, set to `0` at the pole. -/
noncomputable def angleFun (θ : X → ℝ) (z : X) : ℂ :=
  if z = x₀ then 0 else (Real.exp (-G z) : ℂ) * (τ z : ℂ) * (Circle.exp (θ z) : ℂ)

/-- `θ` is an *angle branch* on `V`: continuous there, and `e^{−G} · τ · e^{iθ}` is a modulus
branch on `V`. -/
def IsAngleBranch (θ : X → ℝ) (V : Set X) : Prop :=
  ContinuousOn θ V ∧ IsModulusBranch G x₀ (angleFun G x₀ τ θ) V

variable {G x₀ τ}

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem angleFun_congr {θ₁ θ₂ : X → ℝ} {z : X} (h : θ₁ z = θ₂ z) :
    angleFun G x₀ τ θ₁ z = angleFun G x₀ τ θ₂ z := by
  simp only [angleFun, h]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem angleFun_pole (θ : X → ℝ) : angleFun G x₀ τ θ x₀ = 0 := by
  simp [angleFun]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem norm_angleFun (θ : X → ℝ) {z : X} (hz : z ≠ x₀) :
    ‖angleFun G x₀ τ θ z‖ = Real.exp (-G z) := by
  simp only [angleFun, hz, ↓reduceIte]
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, mul_one]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem angleFun_add_const (θ : X → ℝ) (s : ℝ) :
    angleFun G x₀ τ (fun z ↦ θ z + s) = fun z ↦ (Circle.exp s : ℂ) * angleFun G x₀ τ θ z := by
  funext z
  by_cases hz : z = x₀
  · simp [angleFun, hz]
  · simp only [angleFun, hz, ↓reduceIte]
    rw [Circle.exp_add, Circle.coe_mul]
    ring

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The angle form of a modulus branch: if `τ · e^{iθ} = phase ψ` then `angleFun θ = ψ`. -/
theorem angleFun_eq_of_phase {θ : X → ℝ} {ψ : X → ℂ} {z : X} (hz : z ≠ x₀)
    (hnorm : ‖ψ z‖ = Real.exp (-G z)) (h : τ z * Circle.exp (θ z) = phase (ψ z)) :
    angleFun G x₀ τ θ z = ψ z := by
  have hψne : ψ z ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]; exact (Real.exp_pos _).ne'
  have hne : ((Real.exp (-G z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [angleFun, hz, ↓reduceIte]
  rw [mul_assoc, ← Circle.coe_mul, h, coe_phase hψne, hnorm]
  exact mul_div_cancel₀ _ hne

namespace IsAngleBranch

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem mono {θ : X → ℝ} {V W : Set X} (h : IsAngleBranch G x₀ τ θ V) (hWV : W ⊆ V) :
    IsAngleBranch G x₀ τ θ W :=
  ⟨h.1.mono hWV, h.2.mono hWV⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem add_const {θ : X → ℝ} {V : Set X} (h : IsAngleBranch G x₀ τ θ V) (s : ℝ) :
    IsAngleBranch G x₀ τ (fun z ↦ θ z + s) V := by
  refine ⟨h.1.add continuousOn_const, ?_⟩
  rw [angleFun_add_const]
  exact isModulusBranch_const_mul h.2 (Circle.norm_coe _)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A continuous `θ` whose angle form agrees on an open set with a holomorphic map is an angle
branch there. -/
theorem of_eqOn {θ : X → ℝ} {ψ : X → ℂ} {V : Set X} (hVo : IsOpen V) (hθ : ContinuousOn θ V)
    (hψ : HolomorphicOn ψ V) (heq : EqOn (angleFun G x₀ τ θ) ψ V) :
    IsAngleBranch G x₀ τ θ V :=
  ⟨hθ, HolomorphicOn.congr_of_eqOn_open hVo hψ heq, fun _ hz ↦ norm_angleFun θ hz.2⟩

/-- **Rigidity.** Two angle branches on an open `V` that agree at a point agree near it. -/
theorem eqOn_nhds [T2Space X] {θ₁ θ₂ : X → ℝ} {V : Set X} (hVo : IsOpen V)
    (h₁ : IsAngleBranch G x₀ τ θ₁ V) (h₂ : IsAngleBranch G x₀ τ θ₂ V) {y : X} (hy : y ∈ V)
    (hθ : θ₁ y = θ₂ y) : ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧ EqOn θ₁ θ₂ W := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  set W := connectedComponentIn V y with hW_def
  have hWo : IsOpen W := hVo.connectedComponentIn
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hyW : y ∈ W := mem_connectedComponentIn hy
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  obtain ⟨y₀, hy₀W, hy₀ne⟩ := exists_mem_ne_pole (x₀ := x₀) hWo hyW
  obtain ⟨c, -, hc⟩ :=
    IsModulusBranch.exists_unimodular hWo hWc (h₁.2.mono hWV) (h₂.2.mono hWV) hy₀W hy₀ne
  -- the unimodular relation off the pole
  have hrel : ∀ z ∈ W, z ≠ x₀ → (Circle.exp (θ₁ z) : ℂ) = c * Circle.exp (θ₂ z) := by
    intro z hz hzne
    have h := hc hz
    simp only [angleFun, hzne, ↓reduceIte] at h
    have hne : ((Real.exp (-G z) : ℝ) : ℂ) * (τ z : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
    apply mul_left_cancel₀ hne
    linear_combination h
  set s := θ₁ y₀ - θ₂ y₀ with hs_def
  have hcs : c = Circle.exp s := by
    have h0 := hrel y₀ hy₀W hy₀ne
    have hsplit : θ₁ y₀ = s + θ₂ y₀ := by rw [hs_def]; ring
    rw [hsplit, Circle.exp_add, Circle.coe_mul] at h0
    exact (mul_right_cancel₀ (Circle.coe_ne_zero _) h0).symm
  have hrel' : ∀ z ∈ W, z ≠ x₀ → Circle.exp (θ₁ z) = Circle.exp (θ₂ z + s) := by
    intro z hz hzne
    ext1
    rw [Circle.exp_add, Circle.coe_mul, hrel z hz hzne, hcs, mul_comm]
  have hall : ∀ z ∈ W, Circle.exp (θ₁ z) = Circle.exp (θ₂ z + s) := by
    intro z hz
    obtain rfl | hzne := eq_or_ne z x₀
    · have := nhdsNE_neBot_surface z
      have hc₁ : ContinuousAt (fun w ↦ Circle.exp (θ₁ w)) z :=
        Circle.exp.continuous.continuousAt.comp
          ((h₁.1.mono hWV).continuousAt (hWo.mem_nhds hz))
      have hc₂ : ContinuousAt (fun w ↦ Circle.exp (θ₂ w + s)) z :=
        Circle.exp.continuous.continuousAt.comp
          (((h₂.1.mono hWV).continuousAt (hWo.mem_nhds hz)).add continuousAt_const)
      have hev : (fun w ↦ Circle.exp (θ₁ w)) =ᶠ[𝓝[≠] z] (fun w ↦ Circle.exp (θ₂ w + s)) := by
        filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds hz), self_mem_nhdsWithin] with w hw hwne
        exact hrel' w hw hwne
      exact tendsto_nhds_unique (hc₁.tendsto.mono_left nhdsWithin_le_nhds)
        ((hc₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact hrel' z hz hzne
  have heq : EqOn θ₁ (fun z ↦ θ₂ z + s) W :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hWc (h₁.1.mono hWV)
      ((h₂.1.mono hWV).add continuousOn_const) (fun z hz ↦ hall z hz) hy₀W
      (by simp only [hs_def]; ring)
  have hs0 : s = 0 := by
    have h := heq hyW
    simp only at h
    linarith
  refine ⟨W, hWo, hyW, hWV, fun z hz ↦ ?_⟩
  have h := heq hz
  simp only [hs0, add_zero] at h
  exact h

end IsAngleBranch

/-! ## Existence of angle branches -/

/-- **Angle branch at the pole**, agreeing with the pole branch `ψ` of `exists_branch_pole`. -/
theorem exists_angleBranch_pole [T2Space X] {U : Set X} (hUo : IsOpen U)
    (hG : IsGreenFunction U x₀ G) (hτc : ContinuousOn τ (U \ {x₀}))
    (hτ : PhaseDegreeOne τ x₀) :
    ∃ W θ ψ, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ IsAngleBranch G x₀ τ θ W ∧
      EqOn (angleFun G x₀ τ θ) ψ W ∧
      ∃ e ∈ riemannAtlas X, x₀ ∈ e.source ∧ e x₀ = 0 ∧ deriv (ψ ∘ e.symm) 0 ≠ 0 := by
  obtain ⟨V₀, ψ, hV₀o, -, hx₀V₀, hV₀U, hψ, hψ0, e, he, hx₀e, he0, hderiv⟩ :=
    exists_branch_pole hG
  obtain ⟨k, hk, hτk⟩ := hτ.exists_of_deriv he hx₀e (F := ψ) (by rwa [he0])
  rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hτk
  obtain ⟨N, hN, hNo, hx₀N⟩ := hτk
  set N' := N ∩ V₀ with hN'_def
  have hN'o : IsOpen N' := hNo.inter hV₀o
  have hψne : ∀ z ∈ V₀, z ≠ x₀ → ψ z ≠ 0 := by
    intro z hz hzne
    rw [← norm_ne_zero_iff, hψ.2 z ⟨hz, hzne⟩]; exact (Real.exp_pos _).ne'
  -- `k = (phase ψ)⁻¹ · τ` off the pole
  have hkeq : ∀ z ∈ N', z ≠ x₀ → k z = (phase (ψ z))⁻¹ * τ z := by
    intro z hz hzne
    have h := hN z hz.1 hzne
    rw [hψ0, sub_zero] at h
    rw [h, inv_mul_cancel_left]
  have hkc : ContinuousOn k N' := by
    intro z hz
    obtain rfl | hzne := eq_or_ne z x₀
    · exact hk.continuousWithinAt
    · refine ContinuousAt.continuousWithinAt ?_
      have hpo : IsOpen (N' \ {x₀}) := hN'o.sdiff isClosed_singleton
      have hzU : z ∈ U \ {x₀} := ⟨hV₀U hz.2, hzne⟩
      have hτz : ContinuousAt τ z :=
        hτc.continuousAt ((hUo.sdiff isClosed_singleton).mem_nhds hzU)
      have hψz : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hV₀o.mem_nhds hz.2)
      have hc : ContinuousAt (fun w ↦ (phase (ψ w))⁻¹ * τ w) z :=
        ((continuousAt_phase (hψne z hz.2 hzne)).comp hψz).inv.mul hτz
      refine hc.congr ?_
      filter_upwards [hpo.mem_nhds ⟨hz, hzne⟩] with w hw
      exact (hkeq w hw.1 hw.2).symm
  obtain ⟨W, θ, hWo, hx₀W, hWN, hθc, hθ⟩ := exists_local_circle_lift hN'o hkc.inv ⟨hx₀N, hx₀V₀⟩
  have heq : EqOn (angleFun G x₀ τ θ) ψ W := by
    intro z hz
    obtain rfl | hzne := eq_or_ne z x₀
    · rw [angleFun_pole, hψ0]
    · have hzN := hWN hz
      refine angleFun_eq_of_phase hzne (hψ.2 z ⟨hzN.2, hzne⟩) ?_
      rw [hθ z hz]
      show τ z * (k z)⁻¹ = phase (ψ z)
      rw [hkeq z hzN hzne, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  refine ⟨W, θ, ψ, hWo, hx₀W, fun z hz ↦ hV₀U (hWN hz).2,
    IsAngleBranch.of_eqOn hWo hθc (hψ.1.mono fun z hz ↦ (hWN hz).2) heq, heq,
    e, he, hx₀e, he0, hderiv⟩

/-- **Angle branches exist** near every point of `U`. -/
theorem exists_angleBranch [T2Space X] {U : Set X} (hUo : IsOpen U)
    (hG : IsGreenFunction U x₀ G) (hτc : ContinuousOn τ (U \ {x₀}))
    (hτ : PhaseDegreeOne τ x₀) {y : X} (hy : y ∈ U) :
    ∃ W θ, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧ IsAngleBranch G x₀ τ θ W := by
  obtain rfl | hyne := eq_or_ne y x₀
  · obtain ⟨W, θ, -, hWo, hyW, hWU, hθ, -⟩ := exists_angleBranch_pole hUo hG hτc hτ
    exact ⟨W, θ, hWo, hyW, hWU, hθ⟩
  obtain ⟨V, ψ, hVo, -, hyV, hVs, hψ⟩ := exists_branch_away hUo hG ⟨hy, hyne⟩
  have hψne : ∀ z ∈ V, ψ z ≠ 0 := by
    intro z hz
    rw [← norm_ne_zero_iff, hψ.2 z ⟨hz, (hVs hz).2⟩]; exact (Real.exp_pos _).ne'
  set σ : X → Circle := fun z ↦ phase (ψ z) * (τ z)⁻¹ with hσ_def
  have hσc : ContinuousOn σ V := by
    intro z hz
    have hτz : ContinuousWithinAt τ V z := (hτc.mono hVs) z hz
    exact ((continuousAt_phase (hψne z hz)).comp_continuousWithinAt
      (hψ.1.continuousOn z hz)).mul hτz.inv
  obtain ⟨W, θ, hWo, hyW, hWV, hθc, hθ⟩ := exists_local_circle_lift hVo hσc hyV
  have heq : EqOn (angleFun G x₀ τ θ) ψ W := by
    intro z hz
    have hzV := hWV hz
    refine angleFun_eq_of_phase (hVs hzV).2 (hψ.2 z ⟨hzV, (hVs hzV).2⟩) ?_
    rw [hθ z hz]
    show τ z * (phase (ψ z) * (τ z)⁻¹) = phase (ψ z)
    rw [mul_comm (phase _), mul_inv_cancel_left]
  exact ⟨W, θ, hWo, hyW, hWV.trans (hVs.trans sdiff_subset),
    IsAngleBranch.of_eqOn hWo hθc (hψ.1.mono hWV) heq⟩

/-! ## The étale space of angles -/

/-- Points of the angle étale space: a point of `U` and a real value (the angle there). -/
@[ext]
structure AngEtale (G : X → ℝ) (x₀ : X) (τ : X → Circle) (U : Set X) where
  /-- The base point. -/
  pt : ↥U
  /-- The value of the angle. -/
  val : ℝ

namespace AngEtale

variable {U : Set X}

instance : AddAction ℝ (AngEtale G x₀ τ U) where
  vadd s q := ⟨q.pt, s + q.val⟩
  zero_vadd q := by
    show AngEtale.mk q.pt (0 + q.val) = q
    rw [zero_add]
  add_vadd s₁ s₂ q := by
    show AngEtale.mk q.pt (s₁ + s₂ + q.val) = AngEtale.mk q.pt (s₁ + (s₂ + q.val))
    rw [add_assoc]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp] theorem vadd_pt (s : ℝ) (q : AngEtale G x₀ τ U) : (s +ᵥ q).pt = q.pt := rfl

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp] theorem vadd_val (s : ℝ) (q : AngEtale G x₀ τ U) : (s +ᵥ q).val = s + q.val := rfl

/-- The graph of an angle branch. -/
def graph (V : Set X) (θ : X → ℝ) : Set (AngEtale G x₀ τ U) :=
  {q | (q.pt : X) ∈ V ∧ q.val = θ q.pt}

variable (G x₀ τ U) in
/-- Generating open sets: graphs of angle branches over open sets. -/
def graphSets : Set (Set (AngEtale G x₀ τ U)) :=
  {S | ∃ V θ, IsOpen V ∧ IsAngleBranch G x₀ τ θ V ∧ S = graph V θ}

instance : TopologicalSpace (AngEtale G x₀ τ U) :=
  TopologicalSpace.generateFrom (graphSets G x₀ τ U)

/-- The projection to `U`. -/
def proj (q : AngEtale G x₀ τ U) : ↥U := q.pt

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isOpen_graph {V : Set X} {θ : X → ℝ} (hVo : IsOpen V) (hθ : IsAngleBranch G x₀ τ θ V) :
    IsOpen (graph V θ : Set (AngEtale G x₀ τ U)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, θ, hVo, hθ, rfl⟩

variable [T2Space X] (hUo : IsOpen U) (hG : IsGreenFunction U x₀ G)
  (hτc : ContinuousOn τ (U \ {x₀})) (hτ : PhaseDegreeOne τ x₀)
include hUo hG hτc hτ

/-- Every point lies on the graph of an angle branch. -/
theorem exists_mem_graph (q : AngEtale G x₀ τ U) :
    ∃ V θ, IsOpen V ∧ IsAngleBranch G x₀ τ θ V ∧ q ∈ graph V θ := by
  obtain ⟨W, θ, hWo, hqW, -, hθ⟩ := exists_angleBranch hUo hG hτc hτ q.pt.2
  refine ⟨W, fun z ↦ θ z + (q.val - θ q.pt), hWo, hθ.add_const _, hqW, ?_⟩
  ring

theorem isTopologicalBasis :
    TopologicalSpace.IsTopologicalBasis (graphSets G x₀ τ U) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro S₁ ⟨V₁, θ₁, hV₁o, h₁, rfl⟩ S₂ ⟨V₂, θ₂, hV₂o, h₂, rfl⟩ q ⟨⟨hq₁, hv₁⟩, ⟨hq₂, hv₂⟩⟩
    obtain ⟨W, hWo, hqW, hWV, hEq⟩ := IsAngleBranch.eqOn_nhds (hV₁o.inter hV₂o)
      (h₁.mono inter_subset_left) (h₂.mono inter_subset_right) ⟨hq₁, hq₂⟩ (hv₁.symm.trans hv₂)
    refine ⟨graph W θ₁, ⟨W, θ₁, hWo, h₁.mono (hWV.trans inter_subset_left), rfl⟩,
      ⟨hqW, hv₁⟩, ?_⟩
    rintro p ⟨hpW, hpv⟩
    exact ⟨⟨(hWV hpW).1, hpv⟩, (hWV hpW).2, hpv.trans (hEq hpW)⟩
  · rw [sUnion_eq_univ_iff]
    intro q
    obtain ⟨V, θ, hVo, hθ, hq⟩ := exists_mem_graph hUo hG hτc hτ q
    exact ⟨graph V θ, ⟨V, θ, hVo, hθ, rfl⟩, hq⟩

theorem continuous_proj : Continuous (proj (G := G) (x₀ := x₀) (τ := τ) (U := U)) := by
  rw [continuous_def]
  intro O hO
  rw [(isTopologicalBasis hUo hG hτc hτ).isOpen_iff]
  intro q hq
  obtain ⟨O', hO'o, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨V, θ, hVo, hθ, hqV, hqv⟩ := exists_mem_graph hUo hG hτc hτ q
  exact ⟨graph (V ∩ O') θ, ⟨_, θ, hVo.inter hO'o, hθ.mono inter_subset_left, rfl⟩,
    ⟨⟨hqV, hq⟩, hqv⟩, fun p hp ↦ hp.1.2⟩

theorem isOpenMap_proj : IsOpenMap (proj (G := G) (x₀ := x₀) (τ := τ) (U := U)) := by
  refine (isTopologicalBasis hUo hG hτc hτ).isOpenMap_iff.2 ?_
  rintro _ ⟨V, θ, hVo, hθ, rfl⟩
  have himg : proj '' (graph V θ : Set (AngEtale G x₀ τ U)) = Subtype.val ⁻¹' V := by
    ext a
    constructor
    · rintro ⟨q, ⟨hqV, -⟩, rfl⟩
      exact hqV
    · intro ha
      exact ⟨⟨a, θ a⟩, ⟨ha, rfl⟩, rfl⟩
  rw [himg]
  exact continuous_subtype_val.isOpen_preimage _ hVo

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] hUo hG hτc hτ in
theorem continuous_vadd (s : ℝ) : Continuous (fun q : AngEtale G x₀ τ U ↦ s +ᵥ q) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, θ, hVo, hθ, rfl⟩
  have hpre : (fun q : AngEtale G x₀ τ U ↦ s +ᵥ q) ⁻¹' graph V θ
      = graph V (fun z ↦ θ z + -s) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      change s + q.val = θ q.pt at h2
      exact ⟨h1, show q.val = θ q.pt + -s by linarith⟩
    · rintro ⟨h1, h2⟩
      change q.val = θ q.pt + -s at h2
      exact ⟨h1, show s + q.val = θ q.pt by linarith⟩
  rw [hpre]
  exact isOpen_graph hVo (hθ.add_const _)

/-- **The angle étale space is a quotient covering of `U` for the `ℝ`-translation action.** -/
theorem isAddQuotientCoveringMap :
    IsAddQuotientCoveringMap (proj (G := G) (x₀ := x₀) (τ := τ) (U := U)) ℝ where
  toIsQuotientMap := (isOpenMap_proj hUo hG hτc hτ).isQuotientMap
    (continuous_proj hUo hG hτc hτ) (fun a ↦ ⟨⟨a, 0⟩, rfl⟩)
  continuous_const_vadd := continuous_vadd
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      refine ⟨e₁.val - e₂.val, ?_⟩
      ext1
      · exact h.symm
      · show (e₁.val - e₂.val) + e₂.val = e₁.val
        ring
    · rintro ⟨s, rfl⟩
      rfl
  disjoint e := by
    obtain ⟨V, θ, hVo, hθ, he⟩ := exists_mem_graph hUo hG hτc hτ e
    refine ⟨graph V θ, (isOpen_graph hVo hθ).mem_nhds he, ?_⟩
    rintro g ⟨_, ⟨q, hq, rfl⟩, hq'⟩
    have h1 : q.val = θ q.pt := hq.2
    have h2 : g + q.val = θ q.pt := hq'.2
    linarith

end AngEtale

/-! ## The main theorem -/

open AngEtale in
/-- **Global holomorphic `φ` with `‖φ‖ = e^{−G}` under hom-trivial loops.**

The conclusion of `exists_phi_of_green` with `IsSimplyConnected U` replaced by `IsConnected U`,
`HomTrivialLoops U`, and the existence of a point outside `U` (needed for the unit vortex). -/
theorem exists_phi_of_green_of_homTrivial [T2Space X] [ConnectedSpace X] {U : Set X} {x₀ : X}
    {G : X → ℝ}
    (hUo : IsOpen U) (hx₀ : x₀ ∈ U) (hG : IsGreenFunction U x₀ G)
    (hUconn : IsConnected U) (hU : HomTrivialLoops U) (hb : ∃ b, b ∉ U) :
    ∃ φ : X → ℂ, HolomorphicOn φ U ∧ φ x₀ = 0 ∧
      (∀ x ∈ U \ {x₀}, ‖φ x‖ = Real.exp (-G x)) ∧
      ∃ e ∈ riemannAtlas X, x₀ ∈ e.source ∧ e x₀ = 0 ∧
        deriv (φ ∘ e.symm) 0 ≠ 0 := by
  classical
  obtain ⟨τ, hτc, hτ⟩ := exists_unit_vortex_on hx₀ hb
  have hp : IsAddQuotientCoveringMap (proj (G := G) (x₀ := x₀) (τ := τ) (U := U)) ℝ :=
    isAddQuotientCoveringMap hUo hG hτc hτ
  have hcov : IsCoveringMap (proj (G := G) (x₀ := x₀) (τ := τ) (U := U)) := hp.isCoveringMap
  obtain ⟨Wp, θp, ψp, hWpo, hx₀Wp, -, hθp, hθψ, ep, hep, hx₀ep, hep0, hderivp⟩ :=
    exists_angleBranch_pole hUo hG hτc hτ
  -- instances for the lifting theorem
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : LocallyPathConnectedSpace (↥U) := hUo.locallyPathConnectedSpace
  have : ConnectedSpace ↥U := Subtype.connectedSpace hUconn
  have : PathConnectedSpace ↥U := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  -- basepoints
  set a₀ : ↥U := ⟨x₀, hx₀⟩ with ha₀_def
  set e₀ : AngEtale G x₀ τ U := ⟨a₀, θp x₀⟩ with he₀_def
  have he : (⟨proj, hcov.continuous⟩ : C(AngEtale G x₀ τ U, ↥U)) e₀ = (ContinuousMap.id ↥U) a₀ :=
    rfl
  set eF : proj (G := G) (x₀ := x₀) (τ := τ) (U := U) ⁻¹' {a₀} := ⟨e₀, rfl⟩ with heF_def
  -- the real monodromy homomorphism, killed by hom-triviality
  set ρ := hp.fundamentalGroupToMulOpposite eF with hρ_def
  let χ : Additive (FundamentalGroup ↥U a₀) →+ ℝ :=
    { toFun := fun ξ ↦ Multiplicative.toAdd (ρ (Additive.toMul ξ)).unop
      map_zero' := by
        show Multiplicative.toAdd (ρ 1).unop = 0
        rw [map_one, MulOpposite.unop_one, toAdd_one]
      map_add' := fun ξ η ↦ by
        show Multiplicative.toAdd (ρ (Additive.toMul ξ * Additive.toMul η)).unop = _
        rw [map_mul, MulOpposite.unop_mul, toAdd_mul, add_comm] }
  have := hU x₀ hx₀
  have hχ : χ = 0 := Subsingleton.elim _ _
  have hρ1 : ∀ ζ, ρ ζ = 1 := by
    intro ζ
    have h := DFunLike.congr_fun hχ (Additive.ofMul ζ)
    have h' : Multiplicative.toAdd (ρ ζ).unop = 0 := h
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_one]
    exact h'
  have le : (FundamentalGroup.map (ContinuousMap.id ↥U) a₀).range ≤
      (FundamentalGroup.mapOfEq ⟨proj, hcov.continuous⟩ he).range := by
    rintro ζ -
    have hker : ζ ∈ ρ.ker := hρ1 ζ
    rw [hρ_def, hp.ker_fundamentalGroupToMulOpposite eF, hp.ker_monodromyPerm eF] at hker
    exact hker
  -- the global section
  obtain ⟨F, ⟨hFa, hFlift⟩, -⟩ := hcov.existsUnique_continuousMap_lifts_of_range_le he le
  have hprojF : ∀ a : ↥U, (F a).pt = a := fun a ↦ congrFun hFlift a
  set θh : X → ℝ := fun x ↦ if hx : x ∈ U then (F ⟨x, hx⟩).val else 0 with hθh_def
  set φ : X → ℂ := angleFun G x₀ τ θh with hφ_def
  -- near a point, `θh` is the angle branch whose graph contains the section's value
  have hlocal : ∀ (y : X) (hy : y ∈ U) (W : Set X) (θ : X → ℝ), IsOpen W →
      IsAngleBranch G x₀ τ θ W → F ⟨y, hy⟩ ∈ graph W θ → θh =ᶠ[𝓝 y] θ := by
    intro y hy W θ hWo hθ hmem
    have hpre : IsOpen (F ⁻¹' graph W θ) := (isOpen_graph hWo hθ).preimage F.continuous
    have hWopen : IsOpen (Subtype.val '' (F ⁻¹' graph W θ)) :=
      hUo.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
    filter_upwards [hWopen.mem_nhds ⟨⟨y, hy⟩, hmem, rfl⟩] with x hx
    obtain ⟨a, ha, rfl⟩ := hx
    have ha2 : (F a).val = θ (F a).pt := ha.2
    simp only [hθh_def, dite_eq_left a.2]
    rw [ha2, hprojF a]
  have hφlocal : ∀ (y : X) (hy : y ∈ U) (W : Set X) (θ : X → ℝ), IsOpen W →
      IsAngleBranch G x₀ τ θ W → F ⟨y, hy⟩ ∈ graph W θ → φ =ᶠ[𝓝 y] angleFun G x₀ τ θ := by
    intro y hy W θ hWo hθ hmem
    filter_upwards [hlocal y hy W θ hWo hθ hmem] with z hz
    exact angleFun_congr hz
  refine ⟨φ, ?_, angleFun_pole θh, fun x hx ↦ norm_angleFun θh hx.2, ep, hep, hx₀ep, hep0, ?_⟩
  · -- holomorphy on `U`
    intro y hy
    obtain ⟨W, θ, hWo, hθ, hmem⟩ := exists_mem_graph hUo hG hτc hτ (F ⟨y, hy⟩)
    have hyW : y ∈ W := by
      have h := hmem.1
      rwa [hprojF] at h
    have hev := hφlocal y hy W θ hWo hθ hmem
    have htend : Filter.Tendsto (chartAt ℂ y).symm (𝓝 (chartAt ℂ y y)) (𝓝 y) :=
      ((chartAt ℂ y).symm_map_nhds_eq (mem_chart_source ℂ y)).le
    exact (hθ.2.1 y hyW).congr ((hev.symm).comp_tendsto htend)
  · -- nonzero chart derivative at the pole
    have hmem : F ⟨x₀, hx₀⟩ ∈ graph Wp θp := by
      show F a₀ ∈ graph Wp θp
      rw [hFa]
      exact ⟨hx₀Wp, rfl⟩
    have hevpole : φ =ᶠ[𝓝 x₀] ψp := by
      filter_upwards [hφlocal x₀ hx₀ Wp θp hWpo hθp hmem, hWpo.mem_nhds hx₀Wp] with z hz hzW
      rw [hz, hθψ hzW]
    have h0tgt : (0 : ℂ) ∈ ep.target := hep0 ▸ ep.map_source hx₀ep
    have hsymm0 : ep.symm 0 = x₀ := by rw [← hep0]; exact ep.left_inv hx₀ep
    have htend : Filter.Tendsto ep.symm (𝓝 (0 : ℂ)) (𝓝 x₀) := by
      rw [← hsymm0]; exact ep.continuousAt_symm h0tgt
    have hderiv_congr : (φ ∘ ep.symm) =ᶠ[𝓝 (0 : ℂ)] (ψp ∘ ep.symm) :=
      hevpole.comp_tendsto htend
    rw [hderiv_congr.deriv_eq]
    exact hderivp

end Uniformization

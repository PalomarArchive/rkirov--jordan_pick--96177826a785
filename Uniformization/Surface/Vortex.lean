/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Rado.Surface.Charts
public import Uniformization.Surface.Fill.PolarSide
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Unit vortices on a Riemann surface (plan step L3, lemma M2)

For two distinct points `a ≠ b` of a connected Riemann surface `X` we build a *unit vortex*
`τ : X → Circle`: continuous off `{a, b}`, winding once (`+1`) around `a` and (`−1`) around `b`.
The precise local condition at `a` is `PhaseDegreeOne τ a`: in some maximal-atlas chart `e` at `a`,
`τ = phase (e − e a) · k` on a punctured neighbourhood of `a`, with `k` continuous at `a`.

## Main definitions

* `phase z = Circle.exp (arg z)`, equal to `z / ‖z‖` for `z ≠ 0` (and `1` at `0`).
* `PhaseDegreeOne τ a`: the local degree-one condition at `a` (the statement used by M1).
* `IsVortexPair τ a b`: `τ` continuous on `{a, b}ᶜ`, degree `+1` at `a`, degree `−1` at `b`
  (i.e. `PhaseDegreeOne τ⁻¹ b`).

## Main results

* `PhaseDegreeOne.exists_of_chart`: the degree-one condition holds in *every* maximal-atlas chart.
* `PhaseDegreeOne.exists_of_deriv`: more generally `τ = phase (F − F a) · k` near `a` for any `F`
  whose chart expression has nonzero derivative at `a` (e.g. the pole branch `ψ` of
  `exists_branch_pole`, with `ψ a = 0`).
* `exists_isVortexPair`, `exists_unit_vortex`: the vortex exists for every pair `a ≠ b`.

## Construction

1. A single-chart pair: in a chart disk `ball c (5δ)` with `u, v ∈ ball c δ`, take
   `phase ((z − u)/(z − v))` for `‖z − c‖ < 4δ` and `exp (i χ(‖z − c‖) arg ((z − u)/(z − v)))`
   farther out, with a cutoff `χ` that is `1` on `[0, 4δ]` and `0` on `[5δ, ∞)`.  For
   `‖z − c‖ > 3δ` the quotient lies in the right half plane, so `arg` is continuous there.
2. Composition: a pair `(a, b)` and a pair `(b, c)` multiply to a pair `(a, c)` after redefining
   the value at `b` (the two singularities at `b` cancel; this uses the chart-change lemma).
3. A clopen argument: `{b | b = a ∨ ∃ τ, IsVortexPair τ a b}` is open and closed in connected `X`.
-/

open Set Metric Topology Filter Complex

namespace Uniformization

open Rado

/-! ## The phase of a complex number -/

/-- The phase `z / ‖z‖ ∈ S¹` of a complex number (`1` at `0`), defined as `exp (i · arg z)`. -/
noncomputable def phase (z : ℂ) : Circle := Circle.exp (Complex.arg z)

theorem phase_def (z : ℂ) : phase z = Circle.exp (Complex.arg z) := rfl

theorem coe_phase {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = z / (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [phase, Circle.coe_exp, eq_div_iff hn, mul_comm]
  exact norm_mul_exp_arg_mul_I z

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : phase (z * w) = phase z * phase w := by
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  ext1
  rw [Circle.coe_mul, coe_phase (mul_ne_zero hz hw), coe_phase hz, coe_phase hw, norm_mul]
  push_cast
  field_simp

theorem phase_inv {z : ℂ} (hz : z ≠ 0) : phase z⁻¹ = (phase z)⁻¹ := by
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  ext1
  rw [Circle.coe_inv, coe_phase (inv_ne_zero hz), coe_phase hz, norm_inv]
  push_cast
  field_simp

theorem phase_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : phase (z / w) = phase z / phase w := by
  rw [div_eq_mul_inv, phase_mul hz (inv_ne_zero hw), phase_inv hw, div_eq_mul_inv]

/-- The phase is continuous away from `0`. -/
theorem continuousAt_phase {z : ℂ} (hz : z ≠ 0) : ContinuousAt phase z := by
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr ?_
  have hc : ContinuousAt (fun y : ℂ => y / (‖y‖ : ℂ)) z :=
    continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  refine hc.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  exact (coe_phase hy).symm

/-! ## The local degree-one condition -/

section Local

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Degree one at `a`.** In some maximal-atlas chart `e` at `a`, `τ = phase (e − e a) · k` on a
punctured neighbourhood of `a`, with `k` continuous at `a`.  By `PhaseDegreeOne.exists_of_chart`
the chart can then be taken arbitrary. -/
def PhaseDegreeOne (τ : X → Circle) (a : X) : Prop :=
  ∃ e ∈ riemannAtlas X, a ∈ e.source ∧ ∃ k : X → Circle, ContinuousAt k a ∧
    ∀ᶠ z in 𝓝[≠] a, τ z = phase (e z - e a) * k z

omit [ChartedSpace ℂ X] in
/-- **Local phase change.** If `F` reads in a chart `e` at `a` with nonzero derivative, then
`phase (F − F a) = phase (e − e a) · k` near `a` (punctured), with `k` continuous at `a`. -/
theorem exists_phase_sub_eq_mul {e : OpenPartialHomeomorph X ℂ} {a : X} (ha : a ∈ e.source)
    {F : X → ℂ} (hd : deriv (F ∘ e.symm) (e a) ≠ 0) :
    ∃ k : X → Circle, ContinuousAt k a ∧
      ∀ᶠ z in 𝓝[≠] a, phase (F z - F a) = phase (e z - e a) * k z := by
  set g : ℂ → ℂ := F ∘ e.symm with hg
  have hF : DifferentiableAt ℂ g (e a) := differentiableAt_of_deriv_ne_zero hd
  have hds : ContinuousAt (fun z => dslope g (e a) (e z)) a :=
    ContinuousAt.comp (g := dslope g (e a)) (continuousAt_dslope_same.mpr hF)
      (e.continuousAt ha)
  have hds0 : dslope g (e a) (e a) ≠ 0 := by rwa [dslope_same]
  refine ⟨fun z => phase (dslope g (e a) (e z)), ?_, ?_⟩
  · exact ContinuousAt.comp (g := phase) (continuousAt_phase hds0) hds
  · filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds ha),
      nhdsWithin_le_nhds (hds.eventually_ne hds0), self_mem_nhdsWithin] with z hz hz0 hza
    have hne : e z - e a ≠ 0 := sub_ne_zero.mpr fun h => hza (e.injOn hz ha h)
    have hsub : F z - F a = (e z - e a) * dslope g (e a) (e z) := by
      rw [← smul_eq_mul, sub_smul_dslope]
      simp [hg, e.left_inv hz, e.left_inv ha]
    rw [hsub, phase_mul hne hz0]

namespace PhaseDegreeOne

variable {τ τ' : X → Circle} {a : X}

/-- The degree-one condition holds in every maximal-atlas chart at `a`. -/
theorem exists_of_chart (hτ : PhaseDegreeOne τ a) {e' : OpenPartialHomeomorph X ℂ}
    (he' : e' ∈ riemannAtlas X) (ha' : a ∈ e'.source) :
    ∃ k : X → Circle, ContinuousAt k a ∧ ∀ᶠ z in 𝓝[≠] a, τ z = phase (e' z - e' a) * k z := by
  obtain ⟨e, he, ha, k₀, hk₀, hτe⟩ := hτ
  obtain ⟨k₁, hk₁, h₁⟩ := exists_phase_sub_eq_mul (F := e) ha'
    (deriv_transition_ne_zero he' he ⟨ha', ha⟩)
  refine ⟨fun z => k₁ z * k₀ z, hk₁.mul hk₀, ?_⟩
  filter_upwards [hτe, h₁] with z hz hz₁
  rw [hz, hz₁, mul_assoc]

/-- **Consumer form (for M1).** If `PhaseDegreeOne τ a` and `F` reads in a maximal-atlas chart
`e'` at `a` with nonzero derivative, then `τ = phase (F − F a) · k` near `a` (punctured), with `k`
continuous at `a`.  For the pole branch `ψ` of `exists_branch_pole` (`ψ a = 0`), this says
`τ = phase ψ · k`, so `phase ψ · τ⁻¹ = k⁻¹` extends continuously over `a`. -/
theorem exists_of_deriv (hτ : PhaseDegreeOne τ a) {e' : OpenPartialHomeomorph X ℂ}
    (he' : e' ∈ riemannAtlas X) (ha' : a ∈ e'.source) {F : X → ℂ}
    (hd : deriv (F ∘ e'.symm) (e' a) ≠ 0) :
    ∃ k : X → Circle, ContinuousAt k a ∧ ∀ᶠ z in 𝓝[≠] a, τ z = phase (F z - F a) * k z := by
  obtain ⟨k₂, hk₂, h₂⟩ := hτ.exists_of_chart he' ha'
  obtain ⟨k₁, hk₁, h₁⟩ := exists_phase_sub_eq_mul ha' hd
  refine ⟨fun z => (k₁ z)⁻¹ * k₂ z, hk₁.inv.mul hk₂, ?_⟩
  filter_upwards [h₂, h₁] with z hz hz₁
  rw [hz, hz₁, mul_assoc, mul_inv_cancel_left]

/-- The degree-one condition only depends on `τ` on a punctured neighbourhood. -/
theorem congr (hτ : PhaseDegreeOne τ a) (h : τ =ᶠ[𝓝[≠] a] τ') : PhaseDegreeOne τ' a := by
  obtain ⟨e, he, ha, k, hk, hτe⟩ := hτ
  refine ⟨e, he, ha, k, hk, ?_⟩
  filter_upwards [hτe, h] with z hz hz'
  rw [← hz', hz]

/-- Multiplying by a function continuous at `a` keeps degree one. -/
theorem mul_continuousAt (hτ : PhaseDegreeOne τ a) {h : X → Circle} (hh : ContinuousAt h a) :
    PhaseDegreeOne (fun z => τ z * h z) a := by
  obtain ⟨e, he, ha, k, hk, hτe⟩ := hτ
  refine ⟨e, he, ha, fun z => k z * h z, hk.mul hh, ?_⟩
  filter_upwards [hτe] with z hz
  rw [hz, mul_assoc]

end PhaseDegreeOne

end Local

/-! ## The planar vortex pair -/

/-- The cutoff profile: `1` on `(-∞, 4δ]`, linear on `[4δ, 5δ]`, `0` on `[5δ, ∞)`. -/
noncomputable def vortexCutoff (δ t : ℝ) : ℝ := min 1 (max 0 ((5 * δ - t) / δ))

theorem continuous_vortexCutoff (δ : ℝ) : Continuous (vortexCutoff δ) := by
  unfold vortexCutoff; fun_prop

theorem vortexCutoff_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 4 * δ) : vortexCutoff δ t = 1 := by
  have : 1 ≤ (5 * δ - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  unfold vortexCutoff
  rw [max_eq_right (by linarith), min_eq_left this]

theorem vortexCutoff_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : 5 * δ ≤ t) : vortexCutoff δ t = 0 := by
  have : (5 * δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  unfold vortexCutoff
  rw [max_eq_left this, min_eq_right zero_le_one]

/-- Far from both endpoints the quotient `(z − u)/(z − v)` lies in the right half plane. -/
theorem re_div_sub_pos {z u v : ℂ} (h : ‖u - v‖ < ‖z - v‖) : 0 < ((z - u) / (z - v)).re := by
  have hzv : z - v ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have heq : (z - u) / (z - v) = 1 - (u - v) / (z - v) := by field_simp; ring
  have hq : ‖(u - v) / (z - v)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hzv)]; exact h
  rw [heq, sub_re, one_re]
  linarith [re_le_norm ((u - v) / (z - v))]

/-- The planar vortex pair with endpoints `u` (degree `+1`) and `v` (degree `−1`), trivial
outside `ball c (5δ)`. -/
noncomputable def planarVortex (c u v : ℂ) (δ : ℝ) (z : ℂ) : Circle :=
  if ‖z - c‖ < 4 * δ then phase ((z - u) / (z - v))
  else Circle.exp (vortexCutoff δ ‖z - c‖ * arg ((z - u) / (z - v)))

section Planar

variable {c u v : ℂ} {δ : ℝ}

theorem planarVortex_of_lt {z : ℂ} (hz : ‖z - c‖ < 4 * δ) :
    planarVortex c u v δ z = phase ((z - u) / (z - v)) := ite_eq_left hz

theorem planarVortex_of_ge (hδ : 0 < δ) {z : ℂ} (hz : 5 * δ ≤ ‖z - c‖) :
    planarVortex c u v δ z = 1 := by
  rw [planarVortex, ite_eq_right (by linarith), vortexCutoff_of_ge hδ hz, zero_mul, Circle.exp_zero]

theorem continuousAt_planarVortex (hδ : 0 < δ) (hu : ‖u - c‖ < δ) (hv : ‖v - c‖ < δ) {z : ℂ}
    (hzu : z ≠ u) (hzv : z ≠ v) : ContinuousAt (planarVortex c u v δ) z := by
  have hw : ContinuousAt (fun y : ℂ => (y - u) / (y - v)) z :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hzv)
  by_cases hz : ‖z - c‖ < 4 * δ
  · have hopen : IsOpen {y : ℂ | ‖y - c‖ < 4 * δ} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hph : ContinuousAt (fun y : ℂ => phase ((y - u) / (y - v))) z :=
      ContinuousAt.comp (g := phase)
        (continuousAt_phase (div_ne_zero (sub_ne_zero.mpr hzu) (sub_ne_zero.mpr hzv))) hw
    refine hph.congr ?_
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact (planarVortex_of_lt hy).symm
  · push Not at hz
    have hopen : IsOpen {y : ℂ | 3 * δ < ‖y - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hslit : (z - u) / (z - v) ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (Or.inl (re_div_sub_pos ?_))
      have h1 : ‖u - v‖ < 2 * δ := by
        calc ‖u - v‖ = ‖(u - c) - (v - c)‖ := by ring_nf
          _ ≤ ‖u - c‖ + ‖v - c‖ := norm_sub_le _ _
          _ < 2 * δ := by linarith
      have h2 : ‖z - c‖ - ‖v - c‖ ≤ ‖z - v‖ := by
        have := norm_sub_norm_le (z - c) (v - c)
        calc ‖z - c‖ - ‖v - c‖ ≤ ‖(z - c) - (v - c)‖ := this
          _ = ‖z - v‖ := by ring_nf
      linarith
    have hform : ContinuousAt
        (fun y : ℂ => Circle.exp (vortexCutoff δ ‖y - c‖ * arg ((y - u) / (y - v)))) z := by
      refine Circle.exp.continuous.continuousAt.comp ?_
      refine ContinuousAt.mul ?_ ?_
      · exact ((continuous_vortexCutoff δ).comp
          (continuous_id.sub continuous_const).norm).continuousAt
      · exact ContinuousAt.comp (g := arg) (continuousAt_arg hslit) hw
    refine hform.congr ?_
    filter_upwards [hopen.mem_nhds (show 3 * δ < ‖z - c‖ by linarith)] with y hy
    by_cases hy4 : ‖y - c‖ < 4 * δ
    · rw [planarVortex_of_lt hy4, vortexCutoff_of_le hδ hy4.le, one_mul, phase_def]
    · rw [planarVortex, ite_eq_right hy4]

end Planar

/-! ## Vortex pairs on the surface -/

section Pairs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **A vortex pair `(a, b)`**: `τ` is continuous off `{a, b}`, has degree `+1` at `a` and degree
`−1` at `b` (i.e. `τ⁻¹` has degree `+1` at `b`). -/
def IsVortexPair (τ : X → Circle) (a b : X) : Prop :=
  ContinuousOn τ {a, b}ᶜ ∧ PhaseDegreeOne τ a ∧ PhaseDegreeOne (fun z => (τ z)⁻¹) b

open Classical in
/-- The planar vortex transported through a chart `e`, extended by `1` off the chart. -/
noncomputable def chartVortex (e : OpenPartialHomeomorph X ℂ) (c u v : ℂ) (δ : ℝ) (x : X) :
    Circle :=
  if x ∈ e.source then planarVortex c u v δ (e x) else 1

theorem isVortexPair_chartVortex [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ riemannAtlas X) {c u v : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hball : closedBall c (5 * δ) ⊆ e.target) (hu : ‖u - c‖ < δ) (hv : ‖v - c‖ < δ)
    (huv : u ≠ v) :
    IsVortexPair (chartVortex e c u v δ) (e.symm u) (e.symm v) := by
  have hut : u ∈ e.target := hball (mem_closedBall_iff_norm.mpr (by linarith))
  have hvt : v ∈ e.target := hball (mem_closedBall_iff_norm.mpr (by linarith))
  have hus : e.symm u ∈ e.source := e.map_target hut
  have hvs : e.symm v ∈ e.source := e.map_target hvt
  have heu : e (e.symm u) = u := e.right_inv hut
  have hev : e (e.symm v) = v := e.right_inv hvt
  have hon : ∀ x ∈ e.source, chartVortex e c u v δ x = planarVortex c u v δ (e x) :=
    fun x hx => by rw [chartVortex, ite_eq_left hx]
  -- near an endpoint, the vortex is the explicit quotient phase
  have hnear : ∀ p ∈ e.source, ‖e p - c‖ < δ →
      ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ ‖e z - c‖ < 4 * δ := by
    intro p hp hpc
    have hcont : ContinuousAt (fun z => ‖e z - c‖) p :=
      ((e.continuousAt hp).sub continuousAt_const).norm
    filter_upwards [e.open_source.mem_nhds hp,
      hcont.eventually (gt_mem_nhds (show ‖e p - c‖ < 4 * δ by linarith))] with z hz hz'
    exact ⟨hz, hz'⟩
  have hquot : ∀ z ∈ e.source, ‖e z - c‖ < 4 * δ → e z ≠ u → e z ≠ v →
      chartVortex e c u v δ z = phase (e z - u) * (phase (e z - v))⁻¹ := by
    intro z hz hz4 hzu hzv
    rw [hon z hz, planarVortex_of_lt hz4, phase_div (sub_ne_zero.mpr hzu) (sub_ne_zero.mpr hzv),
      div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · -- continuity off the two endpoints
    intro x hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxs : x ∈ e.source
    · have hxu : e x ≠ u := fun h => hx.1 (by rw [← h, e.left_inv hxs])
      have hxv : e x ≠ v := fun h => hx.2 (by rw [← h, e.left_inv hxs])
      have hc : ContinuousAt (fun y => planarVortex c u v δ (e y)) x :=
        ContinuousAt.comp (g := planarVortex c u v δ)
          (continuousAt_planarVortex hδ hu hv hxu hxv) (e.continuousAt hxs)
      refine hc.congr ?_
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      exact (hon y hy).symm
    · set K : Set X := e.symm '' closedBall c (5 * δ) with hK
      have hKc : IsCompact K :=
        (isCompact_closedBall c (5 * δ)).image_of_continuousOn (e.continuousOn_symm.mono hball)
      have hxK : x ∉ K := by
        rintro ⟨w, hw, rfl⟩
        exact hxs (e.map_target (hball hw))
      refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hys : y ∈ e.source
      · rw [hon y hys]
        refine (planarVortex_of_ge hδ ?_).symm
        by_contra hlt
        push Not at hlt
        exact hy ⟨e y, mem_closedBall_iff_norm.mpr hlt.le, e.left_inv hys⟩
      · rw [chartVortex, ite_eq_right hys]
  · -- degree `+1` at `e.symm u`
    refine ⟨e, he, hus, fun z => (phase (e z - v))⁻¹, ?_, ?_⟩
    · refine ContinuousAt.inv ?_
      refine ContinuousAt.comp (g := phase) ?_ ((e.continuousAt hus).sub continuousAt_const)
      rw [heu]; exact continuousAt_phase (sub_ne_zero.mpr huv)
    · filter_upwards [nhdsWithin_le_nhds (hnear _ hus (by rw [heu]; exact hu)),
        nhdsWithin_le_nhds ((e.continuousAt hus).eventually_ne (by rw [heu]; exact huv)),
        self_mem_nhdsWithin] with z hz hzv hzu
      have hzu' : e z ≠ u := fun h => hzu (by rw [← h, e.left_inv hz.1]; exact mem_singleton _)
      rw [hquot z hz.1 hz.2 hzu' hzv, heu]
  · -- degree `−1` at `e.symm v`
    refine ⟨e, he, hvs, fun z => (phase (e z - u))⁻¹, ?_, ?_⟩
    · refine ContinuousAt.inv ?_
      refine ContinuousAt.comp (g := phase) ?_ ((e.continuousAt hvs).sub continuousAt_const)
      rw [hev]; exact continuousAt_phase (sub_ne_zero.mpr huv.symm)
    · filter_upwards [nhdsWithin_le_nhds (hnear _ hvs (by rw [hev]; exact hv)),
        nhdsWithin_le_nhds ((e.continuousAt hvs).eventually_ne (by rw [hev]; exact huv.symm)),
        self_mem_nhdsWithin] with z hz hzu hzv
      have hzv' : e z ≠ v := fun h => hzv (by rw [← h, e.left_inv hz.1]; exact mem_singleton _)
      rw [hquot z hz.1 hz.2 hzu hzv', hev, mul_inv, inv_inv, mul_comm]


/-- **Local pairs.** Every point has a neighbourhood `N` such that any two distinct points of `N`
are the endpoints of a vortex pair (built in the preferred chart at `p`). -/
theorem exists_nhds_isVortexPair [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X]
    (p : X) : ∃ N ∈ 𝓝 p, ∀ u ∈ N, ∀ v ∈ N, u ≠ v → ∃ τ : X → Circle, IsVortexPair τ u v := by
  set e := chartAt ℂ p with he_def
  have he : e ∈ riemannAtlas X := chartAt_mem_riemannAtlas p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  set δ : ℝ := ε / 6 with hδ_def
  have hδ : 0 < δ := by positivity
  have hball : closedBall (e p) (5 * δ) ⊆ e.target :=
    (closedBall_subset_ball (by rw [hδ_def]; linarith)).trans hεt
  refine ⟨e.source ∩ e ⁻¹' ball (e p) δ,
    inter_mem (e.open_source.mem_nhds hp) ((e.continuousAt hp).preimage_mem_nhds
      (ball_mem_nhds _ hδ)), ?_⟩
  rintro u ⟨hus, hub⟩ v ⟨hvs, hvb⟩ huv
  have h := isVortexPair_chartVortex he hδ hball (mem_ball_iff_norm.mp hub)
    (mem_ball_iff_norm.mp hvb) (fun h => huv (e.injOn hus hvs h))
  rw [e.left_inv hus, e.left_inv hvs] at h
  exact ⟨_, h⟩

/-- **Composition of pairs.** A pair `(a, b)` and a pair `(b, c)` give a pair `(a, c)`: the product
has cancelling singularities at `b`, and is redefined there by its limit. -/
theorem IsVortexPair.trans [T2Space X] {τ₁ τ₂ : X → Circle} {a b c : X}
    (h₁ : IsVortexPair τ₁ a b) (h₂ : IsVortexPair τ₂ b c) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : ∃ τ : X → Circle, IsVortexPair τ a c := by
  classical
  obtain ⟨hc₁, hd₁a, hd₁b⟩ := h₁
  obtain ⟨hc₂, hd₂b, hd₂c⟩ := h₂
  -- near `b` the product equals a function continuous at `b`
  obtain ⟨e₁, he₁, hb₁, k₁, hk₁, hτ₁⟩ := hd₁b
  obtain ⟨k₂, hk₂, hτ₂⟩ := hd₂b.exists_of_chart he₁ hb₁
  set h : X → Circle := fun z => (k₁ z)⁻¹ * k₂ z with hh
  have hhb : ContinuousAt h b := hk₁.inv.mul hk₂
  have hprod : ∀ᶠ z in 𝓝[≠] b, τ₁ z * τ₂ z = h z := by
    filter_upwards [hτ₁, hτ₂] with z hz₁ hz₂
    have : τ₁ z = (phase (e₁ z - e₁ b) * k₁ z)⁻¹ := by rw [← hz₁, inv_inv]
    rw [this, hz₂, hh]
    simp only [mul_inv_rev]
    group
  set τ : X → Circle := Function.update (fun z => τ₁ z * τ₂ z) b (h b) with hτ
  have hτ_ne : ∀ z, z ≠ b → τ z = τ₁ z * τ₂ z := fun z hz => Function.update_of_ne hz _ _
  have hcont_off : ∀ x, x ≠ b → x ∉ ({a, b} : Set X) → x ∉ ({b, c} : Set X) →
      ContinuousAt τ x := by
    intro x hxb hx₁ hx₂
    have h1 : ContinuousAt τ₁ x :=
      hc₁.continuousAt ((Set.toFinite ({a, b} : Set X)).isClosed.isOpen_compl.mem_nhds hx₁)
    have h2 : ContinuousAt τ₂ x :=
      hc₂.continuousAt ((Set.toFinite ({b, c} : Set X)).isClosed.isOpen_compl.mem_nhds hx₂)
    refine (h1.mul h2).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hxb] with z hz
    exact (hτ_ne z hz).symm
  have hev_off : ∀ x, x ≠ b → τ =ᶠ[𝓝[≠] x] fun z => τ₁ z * τ₂ z := by
    intro x hxb
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxb)] with z hz
    exact hτ_ne z hz
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxb : x = b
    · subst hxb
      refine hhb.congr ?_
      filter_upwards [eventually_nhdsWithin_iff.mp hprod] with z hz
      by_cases hzb : z = x
      · subst hzb; simp [hτ]
      · rw [hτ_ne z hzb, hz hzb]
    · refine hcont_off x hxb ?_ ?_
      · simp [hx.1, hxb]
      · simp [hx.2, hxb]
  · -- degree `+1` at `a`: `τ₂` is continuous there
    have h2 : ContinuousAt τ₂ a :=
      hc₂.continuousAt ((Set.toFinite ({b, c} : Set X)).isClosed.isOpen_compl.mem_nhds (by simp [hab, hac]))
    exact (hd₁a.mul_continuousAt h2).congr (hev_off a hab).symm
  · -- degree `−1` at `c`: `τ₁⁻¹` is continuous there
    have h1 : ContinuousAt (fun z => (τ₁ z)⁻¹) c :=
      (hc₁.continuousAt ((Set.toFinite ({a, b} : Set X)).isClosed.isOpen_compl.mem_nhds
        (by simp [hac.symm, hbc.symm]))).inv
    refine (hd₂c.mul_continuousAt h1).congr ?_
    filter_upwards [hev_off c hbc.symm] with z hz
    rw [hz, mul_inv, mul_comm]

end Pairs

/-! ## The global vortex -/

section Global

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- **Vortex pairs exist for every pair of distinct points** of a connected Riemann surface. -/
theorem exists_isVortexPair [T2Space X] [ConnectedSpace X] {a b : X} (hab : a ≠ b) :
    ∃ τ : X → Circle, IsVortexPair τ a b := by
  set S : Set X := {b | b = a ∨ ∃ τ : X → Circle, IsVortexPair τ a b} with hS
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun b hb => ?_
    obtain ⟨N, hN, hNpair⟩ := exists_nhds_isVortexPair b
    by_cases hba : b = a
    · subst hba
      filter_upwards [hN] with c hc
      by_cases hcb : c = b
      · exact Or.inl hcb
      · exact Or.inr (hNpair b (mem_of_mem_nhds hN) c hc (Ne.symm hcb))
    · obtain ⟨τ₁, h₁⟩ := hb.resolve_left hba
      filter_upwards [hN, isOpen_ne.mem_nhds hba] with c hc hca
      by_cases hcb : c = b
      · exact hcb ▸ hb
      · obtain ⟨τ₂, h₂⟩ := hNpair b (mem_of_mem_nhds hN) c hc (Ne.symm hcb)
        exact Or.inr (h₁.trans h₂ (Ne.symm hba) (Ne.symm hcb) (Ne.symm hca))
  have hclosed : IsClosed S := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun b hb => ?_)
    simp only [hS, mem_compl_iff, mem_ofPred_eq, not_or, not_exists] at hb
    obtain ⟨N, hN, hNpair⟩ := exists_nhds_isVortexPair b
    filter_upwards [hN, isOpen_ne.mem_nhds hb.1] with c hc hca
    rintro (hc' | ⟨τ₁, h₁⟩)
    · exact hca hc'
    · by_cases hcb : c = b
      · exact hb.2 τ₁ (hcb ▸ h₁)
      · obtain ⟨τ₂, h₂⟩ := hNpair c hc b (mem_of_mem_nhds hN) hcb
        obtain ⟨τ, hτ⟩ := h₁.trans h₂ (Ne.symm hca) hcb (Ne.symm hb.1)
        exact hb.2 τ hτ
  have hSuniv : S = univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨a, Or.inl rfl⟩)
  have hbS : b ∈ S := hSuniv ▸ mem_univ b
  exact hbS.resolve_left (Ne.symm hab)

/-- **M2: the unit vortex.** On a connected Riemann surface, for `a ≠ b` there is a phase
`τ : X → Circle`, continuous off `{a, b}`, of degree one at `a`. -/
theorem exists_unit_vortex [T2Space X] [ConnectedSpace X] {a b : X} (hab : a ≠ b) :
    ∃ τ : X → Circle, ContinuousOn τ {a, b}ᶜ ∧ PhaseDegreeOne τ a := by
  obtain ⟨τ, hc, hd, -⟩ := exists_isVortexPair hab
  exact ⟨τ, hc, hd⟩

/-- **M2, consumer form.** If `a ∈ U` and some point lies outside `U`, there is a phase continuous
on `U ∖ {a}` with degree one at `a` (the hypothesis `hτ` of M1). -/
theorem exists_unit_vortex_on [T2Space X] [ConnectedSpace X] {U : Set X} {a : X} (ha : a ∈ U)
    (hU : ∃ b, b ∉ U) :
    ∃ τ : X → Circle, ContinuousOn τ (U \ {a}) ∧ PhaseDegreeOne τ a := by
  obtain ⟨b, hb⟩ := hU
  obtain ⟨τ, hc, hd⟩ := exists_unit_vortex (a := a) (b := b) (fun h => hb (h ▸ ha))
  refine ⟨τ, hc.mono ?_, hd⟩
  rintro x ⟨hxU, hxa⟩
  simp only [mem_compl_iff, mem_insert_iff, not_or]
  exact ⟨hxa, fun h => hb (h ▸ hxU)⟩

end Global

end Uniformization

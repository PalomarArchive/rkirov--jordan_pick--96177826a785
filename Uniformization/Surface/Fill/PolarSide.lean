/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Rado.Surface.Charts
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Polar side functions at a two-chart junction (design lemmas L3–L6)

Chart-free (pure `ℂ` or generic topology) ingredients of the tube construction of
`Uniformization/TubeDataDesign.md` (§4, §5).

* **L3** `strictMonoOn_norm_sub_of_hasStrictDerivAt`: if `T` has a nonzero strict derivative
  at `w₁`, then `t ↦ ‖T (w₁ + t • v) - T w₁‖` is strictly increasing on some `[0, t₀]`
  (`v ≠ 0`).  Chart corollaries: `deriv_transition_ne_zero` (transition maps between
  maximal-atlas charts have nonzero derivative) and `transition_radial_strictMonoOn`
  (the straight segment of chart `e` starting at `x`, read in chart `e'`, moves strictly
  away from `e' x` near `x`, stays in the chart domains and is continuous).
* **L4** `polar_side`: on the slit disk `ball 0 ρ \ [0, ∞)` a continuous side function `σ`
  whose zero set is exactly a radially monotone arc `c` leaving `0`, with both signs near
  every point of the slit `(0, ρ)` and of the arc.  Helpers: `exists_norm_eq_of_continuousOn`
  (pick `t₁` with `‖c t₁‖ = ρ` by IVT) and `exists_radial_inverse` (the continuous radial
  inverse `τ`).
* **L5** `sign_dichotomy`: a continuous nonvanishing function taking both signs on the union
  of two preconnected "halves" agrees or anti-agrees with the halves' sign.
* **L6** `sidePartition_of_chain`: a chain of open pieces with agreeing side functions on
  consecutive overlaps gives an open clopen-type side partition `chainNeg ⊔ chainPos` of
  `(⋃ i, P i) \ R`; `mem_chainNeg_iff` / `mem_chainPos_iff` read off membership piecewise.

## Deviations from the design statements

* L3 is stated exactly as in the design; additionally the chart-level wrapper
  `transition_radial_strictMonoOn` is provided, which is what the wiring consumes.
  At a junction `q` with segment `n` straight in chart `A = e n` ending at `q` (`A q = b n`)
  and segment `n + 1` straight in chart `B = e (n+1)` starting at `q` (`B q = a (n+1)`),
  apply it with `e := B`, `e' := A`, `x := q`, `v := b (n+1) - a (n+1)`; then
  `B q + t • v = lineMap (a (n+1)) (b (n+1)) t` and `A q = b n`, so the curve is
  `c t := (A (B.symm (lineMap … t)) - b n) / (a n - b n)` up to the normalisation `ζ`.
* L4 (`polar_side`): the side function is `σ ζ = arg (-ζ) - arg (-c (τ ‖ζ‖))` (the `+ π` of
  the design's `β` cancels).  The domain is written `ball 0 ρ \ ofReal '' Ici 0`
  (the design's `ball 0 ρ \ ({0} ∪ ofReal '' Ioo 0 ρ)` is the same set).  The zero set is
  `c '' Ioo 0 t₁` (equivalently `c '' Ico 0 t₁` intersected with the domain, since `c 0 = 0`
  is not in the domain).  An explicit hypothesis `0 < t₁` is added (otherwise `Icc 0 t₁`
  may be empty).  `hoff` is only required on `Ioo 0 t₁`.  The "both signs" clause is split
  into one clause for slit points `(s : ℂ)`, `s ∈ Ioo 0 ρ`, and one for arc points `c t`,
  `t ∈ Ioo 0 t₁`, with witnesses in `U ∩ domain` (they are automatically off the arc since
  `σ ≠ 0` there).  Also exported: `c '' Ioo 0 t₁ ⊆ domain`.
  Transversal vs. tangent (cusp) junctions: no case split is needed.  The reference angle
  `arg (-c (τ s))` is only evaluated for `s > 0`, where it lies in `(-π, π)` by `hoff`;
  whether it tends to `0` (straight continuation), to some interior value (transversal) or to
  `±π` (cusp, arc tangent to the slit) as `s → 0` is irrelevant.
* L5 is stated exactly as in the design.
* L6: the sets are named definitions `chainNeg R P σ` / `chainPos R P σ` instead of `let`s.
  Extra API: `chain_sign_compat` (signs agree on *any* overlap `P i ∩ P j`, off `R`) and
  `mem_chainNeg_iff` / `mem_chainPos_iff` (`x ∈ P i \ R` is on the negative/positive side iff
  `σ i x < 0` / `0 < σ i x`).
-/

open Set Topology Metric Filter Complex
open scoped Real

set_option autoImplicit false

namespace Uniformization

/-! ### L3: radial monotonicity of the curved arc -/

/-- **L3.** If `T` has a nonzero strict derivative at `w₁` and `v ≠ 0`, then
`t ↦ ‖T (w₁ + t • v) - T w₁‖` is strictly increasing on some `[0, t₀]`. -/
theorem strictMonoOn_norm_sub_of_hasStrictDerivAt {T : ℂ → ℂ} {T' w₁ v : ℂ}
    (hT : HasStrictDerivAt T T' w₁) (hT' : T' ≠ 0) (hv : v ≠ 0) :
    ∃ t₀ > 0, StrictMonoOn (fun t : ℝ => ‖T (w₁ + t • v) - T w₁‖) (Icc 0 t₀) := by
  set a : ℂ := v * T' with ha_def
  have ha : 0 < ‖a‖ := norm_pos_iff.2 (mul_ne_zero hv hT')
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set k : ℝ := ‖a‖ / 4 with hk_def
  have hk : 0 < k := by positivity
  have hlo := hT.hasStrictFDerivAt.isLittleO
  have hev := hlo.def (show 0 < k / ‖v‖ by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / (2 * ‖v‖), by positivity, ?_⟩
  set φ : ℝ → ℂ := fun t => T (w₁ + t • v) - T w₁ with hφ
  -- the basic estimate
  have hest : ∀ t ∈ Icc 0 (δ / (2 * ‖v‖)), ∀ t' ∈ Icc 0 (δ / (2 * ‖v‖)), t' ≤ t →
      ‖(φ t - φ t') - (t - t') • a‖ ≤ k * (t - t') := by
    intro t ht t' ht' htt
    have hpt : ∀ s ∈ Icc 0 (δ / (2 * ‖v‖)), dist (w₁ + s • v) w₁ < δ := by
      intro s hs
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      have : s * ‖v‖ ≤ δ / 2 := by
        have h2 := hs.2
        rw [le_div_iff₀ (by positivity)] at h2
        linarith
      linarith
    have hmem : dist (w₁ + t • v, w₁ + t' • v) (w₁, w₁) < δ := by
      rw [Prod.dist_eq]; exact max_lt (hpt t ht) (hpt t' ht')
    have h := hball hmem
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at h
    have e1 : (w₁ + t • v) - (w₁ + t' • v) = (t - t') • v := by
      rw [sub_smul]; abel
    rw [e1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 htt)] at h
    have e2 : (φ t - φ t') - (t - t') • a = T (w₁ + t • v) - T (w₁ + t' • v) - ((t - t') • v) • T' := by
      simp only [hφ, ha_def, smul_eq_mul, Complex.real_smul]; ring
    rw [e2]
    calc _ ≤ k / ‖v‖ * ((t - t') * ‖v‖) := h
      _ = k * (t - t') := by field_simp
  have hφ0 : φ 0 = 0 := by simp [hφ]
  intro t' ht' t ht htt
  simp only
  change ‖φ t'‖ < ‖φ t‖
  set h := t - t' with hh
  have hpos : 0 < h := sub_pos.2 htt
  set E' := φ t' - t' • a with hE'
  set E := (φ t - φ t') - h • a with hE
  have hE'b : ‖E'‖ ≤ k * t' := by
    have := hest t' ht' 0 ⟨le_rfl, by positivity⟩ ht'.1
    rw [hφ0, sub_zero, sub_zero] at this
    exact this
  have hEb : ‖E‖ ≤ k * h := hest t ht t' ht' htt.le
  have hx : φ t' = t' • a + E' := by rw [hE']; abel
  have hd : φ t - φ t' = h • a + E := by rw [hE]; abel
  have hinner : 0 ≤ inner ℝ (φ t') (φ t - φ t') := by
    rw [hd, hx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have i1 := neg_le_of_abs_le (abs_real_inner_le_norm a E)
    have i2 := neg_le_of_abs_le (abs_real_inner_le_norm E' a)
    have i3 := neg_le_of_abs_le (abs_real_inner_le_norm E' E)
    have ht'0 : 0 ≤ t' := ht'.1
    have hEn := norm_nonneg E
    have hEn' := norm_nonneg E'
    have m1 : t' * (‖a‖ * ‖E‖) ≤ t' * (‖a‖ * (k * h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEb ha.le) ht'0
    have m2 : h * (‖E'‖ * ‖a‖) ≤ h * ((k * t') * ‖a‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE'b ha.le) hpos.le
    have m3 : ‖E'‖ * ‖E‖ ≤ (k * t') * (k * h) :=
      mul_le_mul hE'b hEb hEn (by positivity)
    have key : 0 ≤ t' * h * (‖a‖ ^ 2 - 2 * k * ‖a‖ - k ^ 2) := by
      apply mul_nonneg (mul_nonneg ht'0 hpos.le)
      rw [hk_def]; nlinarith [ha]
    nlinarith [mul_le_mul_of_nonneg_left i1 ht'0, mul_le_mul_of_nonneg_left i2 hpos.le]
  have hdne : φ t - φ t' ≠ 0 := by
    intro h0
    have : ‖h • a‖ ≤ k * h := by
      have := hEb; rw [hE, h0, zero_sub, norm_neg] at this; exact this
    rw [norm_smul, Real.norm_of_nonneg hpos.le] at this
    nlinarith
  have hsq : ‖φ t‖ ^ 2 = ‖φ t'‖ ^ 2 + 2 * inner ℝ (φ t') (φ t - φ t') + ‖φ t - φ t'‖ ^ 2 := by
    have := norm_add_sq_real (φ t') (φ t - φ t')
    rwa [add_sub_cancel] at this
  have hdpos : 0 < ‖φ t - φ t'‖ := norm_pos_iff.2 hdne
  have : ‖φ t'‖ ^ 2 < ‖φ t‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this


section Chart

open Rado

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Transition maps between maximal-atlas charts have nonzero derivative. -/
theorem deriv_transition_ne_zero {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ riemannAtlas X) (he' : e' ∈ riemannAtlas X) {x : X}
    (hx : x ∈ e.source ∩ e'.source) :
    deriv (e' ∘ e.symm) (e x) ≠ 0 := by
  have hT := (transition_analyticAt he he' hx).differentiableAt.hasDerivAt
  have hS := (transition_analyticAt he' he ⟨hx.2, hx.1⟩).differentiableAt.hasDerivAt
  have hpt : (e' ∘ e.symm) (e x) = e' x := by simp [e.left_inv hx.1]
  rw [← hpt] at hS
  have hcomp := hS.comp (e x) hT
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.isOpen_inter_preimage_symm e'.open_source
  have hxO : e x ∈ e.target ∩ e.symm ⁻¹' e'.source :=
    ⟨e.map_source hx.1, by simp [e.left_inv hx.1, hx.2]⟩
  have heq : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [hO.mem_nhds hxO] with z hz
    simp [e'.left_inv hz.2, e.right_inv hz.1]
  have h1 := (hcomp.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id (e x))
  exact right_ne_zero_of_mul_eq_one h1

/-- **L3, chart form.** The straight segment of chart `e` starting at `x` in direction
`v ≠ 0`, read in a second maximal-atlas chart `e'`, moves strictly away from `e' x` for small
times; the points stay in the chart domains and the curve is continuous there. -/
theorem transition_radial_strictMonoOn {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ riemannAtlas X) (he' : e' ∈ riemannAtlas X) {x : X}
    (hx : x ∈ e.source ∩ e'.source) {v : ℂ} (hv : v ≠ 0) :
    ∃ t₀ > 0, (∀ t ∈ Icc 0 t₀, e x + t • v ∈ e.target ∧ e.symm (e x + t • v) ∈ e'.source) ∧
      ContinuousOn (fun t : ℝ => e' (e.symm (e x + t • v))) (Icc 0 t₀) ∧
      StrictMonoOn (fun t : ℝ => ‖e' (e.symm (e x + t • v)) - e' x‖) (Icc 0 t₀) := by
  have hT := (transition_analyticAt he he' hx).hasStrictDerivAt
  obtain ⟨t₀, ht₀, hmono⟩ :=
    strictMonoOn_norm_sub_of_hasStrictDerivAt hT (deriv_transition_ne_zero he he' hx) hv
  have hpt : (e' ∘ e.symm) (e x) = e' x := by simp [e.left_inv hx.1]
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.isOpen_inter_preimage_symm e'.open_source
  have hxO : e x ∈ e.target ∩ e.symm ⁻¹' e'.source :=
    ⟨e.map_source hx.1, by simp [e.left_inv hx.1, hx.2]⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hxO
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨min t₀ (r / (2 * ‖v‖)), lt_min ht₀ (by positivity), ?_, ?_, ?_⟩
  · intro t ht
    have hmem : e x + t • v ∈ ball (e x) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have h2 := ht.2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    exact hrO hmem
  · intro t ht
    have hmem : e x + t • v ∈ ball (e x) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have h2 := ht.2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have hO' := hrO hmem
    have hc : ContinuousAt (fun t : ℝ => e x + t • v) t := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ => e.symm (e x + t • v)) t :=
      ContinuousAt.comp (f := fun t : ℝ => e x + t • v) (e.continuousAt_symm hO'.1) hc
    exact (ContinuousAt.comp (f := fun t : ℝ => e.symm (e x + t • v))
      (e'.continuousAt hO'.2) h2).continuousWithinAt
  · intro s hs t ht hst
    have := hmono ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ hst
    simpa only [Function.comp_apply, e.left_inv hx.1] using this

end Chart

/-! ### L4: the polar side function -/

/-- `-ζ` lies in the slit plane iff `ζ` is off the closed positive real ray. -/
theorem neg_mem_slitPlane_iff_not_mem_ray {ζ : ℂ} :
    -ζ ∈ slitPlane ↔ ζ ∉ ((↑) : ℝ → ℂ) '' Ici 0 := by
  rw [mem_slitPlane_iff]
  constructor
  · rintro h ⟨r, hr, rfl⟩
    simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, ne_eq, not_true_eq_false,
      or_false] at h
    exact absurd hr (not_le.2 (neg_pos.1 h))
  · intro h
    by_contra h'
    push Not at h'
    simp only [neg_re, neg_im, neg_eq_zero] at h'
    exact h ⟨ζ.re, neg_nonpos.1 h'.1, Complex.ext (by simp) (by simp [h'.2])⟩

/-- The point `-(s · e^{iφ})`. -/
noncomputable def polarPt (s φ : ℝ) : ℂ := -((s : ℂ) * (cos φ + sin φ * I))

theorem norm_polarPt {s : ℝ} (hs : 0 ≤ s) (φ : ℝ) : ‖polarPt s φ‖ = s := by
  rw [polarPt, norm_neg, norm_mul, norm_cos_add_sin_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg hs]

theorem arg_neg_polarPt {s : ℝ} (hs : 0 < s) {φ : ℝ} (hφ : φ ∈ Ioc (-π) π) :
    arg (-polarPt s φ) = φ := by
  rw [polarPt, neg_neg, arg_mul_cos_add_sin_mul_I hs hφ]

theorem continuous_polarPt (s : ℝ) : Continuous (polarPt s) := by
  unfold polarPt; fun_prop

theorem polarPt_pi {s : ℝ} : polarPt s π = s := by
  simp [polarPt, ← ofReal_cos, ← ofReal_sin, Real.cos_pi, Real.sin_pi]

theorem polarPt_neg_pi {s : ℝ} : polarPt s (-π) = s := by
  simp [polarPt, ← ofReal_cos, ← ofReal_sin, Real.cos_pi, Real.sin_pi]

theorem polarPt_norm_arg (ζ : ℂ) : polarPt ‖-ζ‖ (arg (-ζ)) = ζ := by
  rw [polarPt, norm_mul_cos_add_sin_mul_I, neg_neg]

/-- Points of `ball 0 ρ` off the closed positive real ray have norm in `(0, ρ)`. -/
theorem norm_mem_Ioo_of_mem_slitDisk {ρ : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) ρ \ ((↑) : ℝ → ℂ) '' Ici 0) : ‖ζ‖ ∈ Ioo 0 ρ := by
  refine ⟨norm_pos_iff.2 ?_, by simpa using hζ.1⟩
  rintro rfl
  exact hζ.2 ⟨0, mem_Ici.2 le_rfl, by simp⟩

/-- The inverse of a radially strictly monotone arc, as a continuous function on `ℝ`. -/
theorem exists_radial_inverse {ρ t₁ : ℝ} {c : ℝ → ℂ} (hρ : 0 < ρ) (ht₁ : 0 < t₁)
    (hc : ContinuousOn c (Icc 0 t₁))
    (hc0 : c 0 = 0) (hmono : StrictMonoOn (fun t => ‖c t‖) (Icc 0 t₁)) (hct₁ : ‖c t₁‖ = ρ) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ s ∈ Icc 0 ρ, τ s ∈ Icc 0 t₁) ∧
      (∀ s ∈ Icc 0 ρ, ‖c (τ s)‖ = s) ∧ (∀ t ∈ Icc 0 t₁, τ ‖c t‖ = t) := by
  have hle : ∀ t ∈ Icc 0 t₁, ‖c t‖ ≤ ρ := fun t ht =>
    hct₁ ▸ hmono.monotoneOn ht ⟨ht₁.le, le_rfl⟩ ht.2
  let f : Icc 0 t₁ → Icc 0 ρ := fun t => ⟨‖c t‖, norm_nonneg _, hle t t.2⟩
  have hf : StrictMono f := fun x y hxy => Subtype.mk_lt_mk.2 (hmono x.2 y.2 hxy)
  have hfs : Function.Surjective f := by
    rintro ⟨s, hs⟩
    have hcn : ContinuousOn (fun t => ‖c t‖) (Icc 0 t₁) := continuous_norm.comp_continuousOn hc
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc ht₁.le hcn (by
      simpa only [hc0, norm_zero, hct₁] using hs)
    exact ⟨⟨t, ht⟩, Subtype.ext hts⟩
  let iso := StrictMono.orderIsoOfSurjective f hf hfs
  let g : Icc 0 ρ → ℝ := fun s => (iso.symm s : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp iso.symm.continuous
  refine ⟨IccExtend hρ.le g, hg.Icc_extend', ?_, ?_, ?_⟩
  · intro s hs
    rw [IccExtend_of_mem _ _ hs]; exact (iso.symm ⟨s, hs⟩).2
  · intro s hs
    have := StrictMono.orderIsoOfSurjective_self_symm_apply f hf hfs ⟨s, hs⟩
    rw [IccExtend_of_mem _ _ hs]
    exact congrArg Subtype.val this
  · intro t ht
    have := StrictMono.orderIsoOfSurjective_symm_apply_self f hf hfs ⟨t, ht⟩
    rw [IccExtend_of_mem _ _ (f ⟨t, ht⟩).2]
    exact congrArg Subtype.val this

/-- Choosing the junction radius: an arc from `0` reaches every radius `ρ ∈ (0, ‖c t₀‖]` at
some positive time `t₁ ≤ t₀` (used to produce the `t₁` with `‖c t₁‖ = ρ` of `polar_side`). -/
theorem exists_norm_eq_of_continuousOn {c : ℝ → ℂ} {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀)
    (hc : ContinuousOn c (Icc 0 t₀)) (hc0 : c 0 = 0) (hρ : 0 < ρ) (hρ' : ρ ≤ ‖c t₀‖) :
    ∃ t₁ ∈ Ioc 0 t₀, ‖c t₁‖ = ρ := by
  have hcn : ContinuousOn (fun t => ‖c t‖) (Icc 0 t₀) := continuous_norm.comp_continuousOn hc
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc ht₀ hcn
    (show ρ ∈ Icc ‖c 0‖ ‖c t₀‖ by rw [hc0, norm_zero]; exact ⟨hρ.le, hρ'⟩)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, hts⟩
  rintro rfl
  simp only [hc0, norm_zero] at hts
  exact hρ.ne hts

/-- **L4.** Polar side function on a slit disk.  Let `c : [0, t₁] → ℂ` be a continuous arc
from `c 0 = 0` whose norm increases strictly from `0` to `ρ`, avoiding the closed positive
real ray `[0, ∞)` at interior times.  On the slit disk `D := ball 0 ρ \ [0, ∞)` there is a
continuous `σ : ℂ → ℝ` (namely `σ ζ = arg (-ζ) - arg (-c (τ ‖ζ‖))`, `τ` the radial inverse
of `c`) such that

* `σ ζ = 0 ↔ ζ ∈ c '' Ioo 0 t₁` on `D` (and that arc lies in `D`);
* near every slit point `s ∈ (0, ρ)` and every arc point `c t`, `t ∈ (0, t₁)`, `σ` takes
  both signs at points of `D`.

So `D \ c '' Ioo 0 t₁ = ball 0 ρ \ ([0, ρ) ∪ c '' [0, t₁))` is split by the sign of `σ`. -/
theorem polar_side {ρ t₁ : ℝ} {c : ℝ → ℂ} (hρ : 0 < ρ) (ht₁ : 0 < t₁)
    (hc : ContinuousOn c (Icc 0 t₁))
    (hc0 : c 0 = 0) (hmono : StrictMonoOn (fun t => ‖c t‖) (Icc 0 t₁)) (hct₁ : ‖c t₁‖ = ρ)
    (hoff : ∀ t ∈ Ioo 0 t₁, c t ∉ ((↑) : ℝ → ℂ) '' Ici 0) :
    ∃ σ : ℂ → ℝ,
      ContinuousOn σ (ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0) ∧
      (∀ ζ ∈ ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0, σ ζ = 0 ↔ ζ ∈ c '' Ioo 0 t₁) ∧
      c '' Ioo 0 t₁ ⊆ ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0 ∧
      (∀ s ∈ Ioo 0 ρ, ∀ U ∈ 𝓝 (s : ℂ),
        (∃ ζ ∈ U ∩ (ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0), σ ζ < 0) ∧
        (∃ ζ ∈ U ∩ (ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0), 0 < σ ζ)) ∧
      (∀ t ∈ Ioo 0 t₁, ∀ U ∈ 𝓝 (c t),
        (∃ ζ ∈ U ∩ (ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0), σ ζ < 0) ∧
        (∃ ζ ∈ U ∩ (ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0), 0 < σ ζ)) := by
  set D : Set ℂ := ball 0 ρ \ ((↑) : ℝ → ℂ) '' Ici 0 with hD
  obtain ⟨τ, hτc, hτmem, hτnorm, hτinv⟩ := exists_radial_inverse hρ ht₁ hc hc0 hmono hct₁
  have hτIoo : ∀ s ∈ Ioo 0 ρ, τ s ∈ Ioo 0 t₁ := fun s hs => by
    have hm := hτmem s (Ioo_subset_Icc_self hs)
    have hn := hτnorm s (Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
    · intro h; rw [← h, hc0, norm_zero] at hn; exact hs.1.ne hn
    · intro h; rw [h, hct₁] at hn; exact hs.2.ne' hn
  -- the reference angle
  have hθslit : ∀ s ∈ Ioo 0 ρ, -c (τ s) ∈ slitPlane := fun s hs =>
    neg_mem_slitPlane_iff_not_mem_ray.2 (hoff _ (hτIoo s hs))
  have hθI : ∀ s ∈ Ioo 0 ρ, arg (-c (τ s)) ∈ Ioo (-π) π := fun s hs =>
    ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.1 (hθslit s hs)).1⟩
  set σ : ℂ → ℝ := fun ζ => arg (-ζ) - arg (-c (τ ‖ζ‖)) with hσ
  clear_value σ
  -- values at polar points
  have hpolD : ∀ s ∈ Ioo 0 ρ, ∀ φ ∈ Ioo (-π) π, polarPt s φ ∈ D := by
    intro s hs φ hφ
    refine ⟨by rw [mem_ball_zero_iff, norm_polarPt hs.1.le]; exact hs.2, ?_⟩
    rw [← neg_mem_slitPlane_iff_not_mem_ray, mem_slitPlane_iff_arg,
      arg_neg_polarPt hs.1 (Ioo_subset_Ioc_self hφ)]
    refine ⟨hφ.2.ne, ?_⟩
    rw [neg_ne_zero, ← norm_ne_zero_iff, norm_polarPt hs.1.le]; exact hs.1.ne'
  have hpolσ : ∀ s ∈ Ioo 0 ρ, ∀ φ ∈ Ioo (-π) π, σ (polarPt s φ) = φ - arg (-c (τ s)) := by
    intro s hs φ hφ
    simp only [hσ, arg_neg_polarPt hs.1 (Ioo_subset_Ioc_self hφ), norm_polarPt hs.1.le]
  -- nearby polar points
  have hnear : ∀ s : ℝ, ∀ φ₀ : ℝ, ∀ U ∈ 𝓝 (polarPt s φ₀), ∃ δ > 0, ∀ φ, |φ - φ₀| < δ →
      polarPt s φ ∈ U := by
    intro s φ₀ U hU
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 ((continuous_polarPt s).continuousAt hU)
    exact ⟨δ, hδ, fun φ hφ => hb (by rwa [mem_ball, Real.dist_eq])⟩
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    intro ζ hζ
    have hn := norm_mem_Ioo_of_mem_slitDisk hζ
    have h1 : ContinuousAt (fun ζ : ℂ => arg (-ζ)) ζ :=
      (continuousAt_arg (neg_mem_slitPlane_iff_not_mem_ray.2 hζ.2)).comp continuousAt_neg
    have h2 : ContinuousWithinAt (fun ζ : ℂ => c (τ ‖ζ‖)) D ζ := by
      have hm : MapsTo (fun ζ : ℂ => τ ‖ζ‖) D (Icc 0 t₁) := fun z hz =>
        Ioo_subset_Icc_self (hτIoo _ (norm_mem_Ioo_of_mem_slitDisk hz))
      exact ContinuousWithinAt.comp (f := fun ζ : ℂ => τ ‖ζ‖) (g := c) (hc _ (hm hζ))
        (hτc.comp continuous_norm).continuousWithinAt hm
    have h3 : ContinuousWithinAt (fun ζ : ℂ => arg (-c (τ ‖ζ‖))) D ζ :=
      ContinuousAt.comp_continuousWithinAt (f := fun ζ : ℂ => -c (τ ‖ζ‖))
        (continuousAt_arg (hθslit _ hn)) h2.neg
    rw [hσ]
    exact h1.continuousWithinAt.sub h3
  · -- zero set
    intro ζ hζ
    have hn := norm_mem_Ioo_of_mem_slitDisk hζ
    constructor
    · intro h0
      have harg : arg (-ζ) = arg (-c (τ ‖ζ‖)) := sub_eq_zero.1 (by rw [hσ] at h0; exact h0)
      have hnorm : ‖-ζ‖ = ‖-c (τ ‖ζ‖)‖ := by
        rw [norm_neg, norm_neg, hτnorm _ (Ioo_subset_Icc_self hn)]
      have := ext_norm_arg hnorm harg
      exact ⟨τ ‖ζ‖, hτIoo _ hn, (neg_inj.1 this).symm⟩
    · rintro ⟨t, ht, rfl⟩
      simp only [hσ, hτinv t (Ioo_subset_Icc_self ht), sub_self]
  · -- the arc lies in the slit disk
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, hoff t ht⟩
    rw [mem_ball_zero_iff, ← hct₁]
    exact hmono (Ioo_subset_Icc_self ht) ⟨ht₁.le, le_rfl⟩ ht.2
  · -- both signs near the slit
    intro s hs U hU
    have hθs := hθI s hs
    constructor
    · rw [← polarPt_neg_pi] at hU
      obtain ⟨δ, hδ, hb⟩ := hnear s _ U hU
      set κ := min δ (π + arg (-c (τ s))) / 2 with hκ
      have hκ0 : 0 < κ := by
        have := hθs.1
        have : 0 < min δ (π + arg (-c (τ s))) := lt_min hδ (by linarith)
        positivity
      have hκ1 : κ < δ := by have := min_le_left δ (π + arg (-c (τ s))); linarith
      have hκ2 : κ < π + arg (-c (τ s)) := by have := min_le_right δ (π + arg (-c (τ s))); linarith
      have hφ : -π + κ ∈ Ioo (-π) π := ⟨by linarith, by linarith [hθs.2]⟩
      refine ⟨polarPt s (-π + κ), ⟨hb (-π + κ) ?_, hpolD s hs _ hφ⟩, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · rw [hpolσ s hs _ hφ]; linarith
    · rw [← polarPt_pi] at hU
      obtain ⟨δ, hδ, hb⟩ := hnear s _ U hU
      set κ := min δ (π - arg (-c (τ s))) / 2 with hκ
      have hκ0 : 0 < κ := by have := hθs.2; have : 0 < min δ (π - arg (-c (τ s))) := lt_min hδ (by linarith); positivity
      have hκ1 : κ < δ := by have := min_le_left δ (π - arg (-c (τ s))); linarith
      have hκ2 : κ < π - arg (-c (τ s)) := by have := min_le_right δ (π - arg (-c (τ s))); linarith
      have hφ : π - κ ∈ Ioo (-π) π := ⟨by linarith [hθs.1], by linarith⟩
      refine ⟨polarPt s (π - κ), ⟨hb (π - κ) ?_, hpolD s hs _ hφ⟩, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · rw [hpolσ s hs _ hφ]; linarith
  · -- both signs near the arc
    intro t ht U hU
    set s := ‖c t‖ with hsdef
    have hs : s ∈ Ioo 0 ρ := by
      have h := (show c '' Ioo 0 t₁ ⊆ D from ?_) ⟨t, ht, rfl⟩
      · exact norm_mem_Ioo_of_mem_slitDisk h
      rintro _ ⟨t', ht', rfl⟩
      refine ⟨?_, hoff t' ht'⟩
      rw [mem_ball_zero_iff, ← hct₁]
      exact hmono (Ioo_subset_Icc_self ht') ⟨ht₁.le, le_rfl⟩ ht'.2
    have hθs := hθI s hs
    have hθt : arg (-c (τ s)) = arg (-c t) := by simp only [hsdef, hτinv t (Ioo_subset_Icc_self ht)]
    have hU' : U ∈ 𝓝 (polarPt s (arg (-c (τ s)))) := by
      rw [hθt, hsdef, ← norm_neg, polarPt_norm_arg]; exact hU
    obtain ⟨δ, hδ, hb⟩ := hnear s _ U hU'
    constructor
    · set κ := min δ (π + arg (-c (τ s))) / 2 with hκ
      have hκ0 : 0 < κ := by have := hθs.1; have : 0 < min δ (π + arg (-c (τ s))) := lt_min hδ (by linarith); positivity
      have hκ1 : κ < δ := by have := min_le_left δ (π + arg (-c (τ s))); linarith
      have hκ2 : κ < π + arg (-c (τ s)) := by have := min_le_right δ (π + arg (-c (τ s))); linarith
      have hφ : arg (-c (τ s)) - κ ∈ Ioo (-π) π := ⟨by linarith, by linarith [hθs.2]⟩
      refine ⟨polarPt s (arg (-c (τ s)) - κ), ⟨hb _ ?_, hpolD s hs _ hφ⟩, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · rw [hpolσ s hs _ hφ]; linarith
    · set κ := min δ (π - arg (-c (τ s))) / 2 with hκ
      have hκ0 : 0 < κ := by have := hθs.2; have : 0 < min δ (π - arg (-c (τ s))) := lt_min hδ (by linarith); positivity
      have hκ1 : κ < δ := by have := min_le_left δ (π - arg (-c (τ s))); linarith
      have hκ2 : κ < π - arg (-c (τ s)) := by have := min_le_right δ (π - arg (-c (τ s))); linarith
      have hφ : arg (-c (τ s)) + κ ∈ Ioo (-π) π := ⟨by linarith [hθs.1], by linarith⟩
      refine ⟨polarPt s (arg (-c (τ s)) + κ), ⟨hb _ ?_, hpolD s hs _ hφ⟩, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · rw [hpolσ s hs _ hφ]; linarith

/-! ### L5: sign dichotomy -/

section Sign

variable {X : Type*} [TopologicalSpace X]

/-- A continuous nonvanishing real function on a preconnected set has constant sign. -/
theorem pos_or_neg_of_isPreconnected {H : Set X} {g : X → ℝ}
    (hH : IsPreconnected H) (hg : ContinuousOn g H) (hg0 : ∀ x ∈ H, g x ≠ 0) :
    (∀ x ∈ H, 0 < g x) ∨ (∀ x ∈ H, g x < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := h
  obtain ⟨z, hz, hz0⟩ := (hH.image g hg).Icc_subset (mem_image_of_mem g hx)
    (mem_image_of_mem g hy) ⟨hx', hy'⟩
  exact hg0 z hz hz0

/-- **L5.** Opposite halves: `f` is positive on `H₁`, negative on `H₂`; a continuous
nonvanishing `g` taking both signs on `H₁ ∪ H₂` has, on `U ⊆ H₁ ∪ H₂`, the same sign as `f`
or the opposite one. -/
theorem sign_dichotomy {U H₁ H₂ : Set X} {f g : X → ℝ} (hU : U ⊆ H₁ ∪ H₂)
    (h₁ : IsPreconnected H₁) (h₂ : IsPreconnected H₂)
    (hf1 : ∀ x ∈ H₁, 0 < f x) (hf2 : ∀ x ∈ H₂, f x < 0)
    (hg : ContinuousOn g (H₁ ∪ H₂)) (hg0 : ∀ x ∈ H₁ ∪ H₂, g x ≠ 0)
    (hboth : (∃ x ∈ H₁ ∪ H₂, g x < 0) ∧ (∃ x ∈ H₁ ∪ H₂, 0 < g x)) :
    (∀ x ∈ U, 0 < f x ↔ 0 < g x) ∨ (∀ x ∈ U, 0 < f x ↔ g x < 0) := by
  obtain ⟨⟨xn, hxn, hgxn⟩, ⟨xp, hxp, hgxp⟩⟩ := hboth
  have hs1 := pos_or_neg_of_isPreconnected h₁ (hg.mono subset_union_left)
    (fun x hx => hg0 x (Or.inl hx))
  have hs2 := pos_or_neg_of_isPreconnected h₂ (hg.mono subset_union_right)
    (fun x hx => hg0 x (Or.inr hx))
  rcases hs1 with hs1 | hs1 <;> rcases hs2 with hs2 | hs2
  · exfalso
    rcases hxn with h | h
    · exact (hs1 xn h).not_gt hgxn
    · exact (hs2 xn h).not_gt hgxn
  · left
    intro x hx
    rcases hU hx with h | h
    · exact ⟨fun _ => hs1 x h, fun _ => hf1 x h⟩
    · exact ⟨fun hf => absurd hf (hf2 x h).not_gt, fun hg' => absurd hg' (hs2 x h).not_gt⟩
  · right
    intro x hx
    rcases hU hx with h | h
    · exact ⟨fun _ => hs1 x h, fun _ => hf1 x h⟩
    · exact ⟨fun hf => absurd hf (hf2 x h).not_gt, fun hg' => absurd hg' (hs2 x h).not_gt⟩
  · exfalso
    rcases hxp with h | h
    · exact (hs1 xp h).not_gt hgxp
    · exact (hs2 xp h).not_gt hgxp

end Sign

/-! ### L6: side partition from a chain of pieces -/

section Chain

variable {X : Type*}

/-- The negative side of a chain of pieces `P i` with side functions `σ i`, off `R`. -/
def chainNeg (R : Set X) (P : ℕ → Set X) (σ : ℕ → X → ℝ) : Set X :=
  ⋃ i, {x | x ∈ P i \ R ∧ σ i x < 0}

/-- The positive side of a chain of pieces `P i` with side functions `σ i`, off `R`. -/
def chainPos (R : Set X) (P : ℕ → Set X) (σ : ℕ → X → ℝ) : Set X :=
  ⋃ i, {x | x ∈ P i \ R ∧ 0 < σ i x}

/-- Side functions of a chain agree in sign wherever two pieces meet. -/
theorem chain_sign_compat {R : Set X} {P : ℕ → Set X} {σ : ℕ → X → ℝ}
    (hfar : ∀ i j, i + 2 ≤ j → Disjoint (P i) (P j))
    (hagree : ∀ i, ∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < σ i x ↔ 0 < σ (i + 1) x))
    {i j : ℕ} {x : X} (hi : x ∈ P i \ R) (hj : x ∈ P j \ R) :
    (0 < σ i x ↔ 0 < σ j x) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases Nat.lt_or_ge (i + 1) j with h | h
    · exact absurd hj.1 (Set.disjoint_left.1 (hfar i j (by omega)) hi.1)
    · obtain rfl : j = i + 1 := by omega
      exact hagree i x ⟨⟨hi.1, hj.1⟩, hi.2⟩
  · exact Iff.rfl
  · rcases Nat.lt_or_ge (j + 1) i with h | h
    · exact absurd hi.1 (Set.disjoint_left.1 (hfar j i (by omega)) hj.1)
    · obtain rfl : i = j + 1 := by omega
      exact (hagree j x ⟨⟨hj.1, hi.1⟩, hj.2⟩).symm

theorem mem_chainPos_iff {R : Set X} {P : ℕ → Set X} {σ : ℕ → X → ℝ}
    (hfar : ∀ i j, i + 2 ≤ j → Disjoint (P i) (P j))
    (hagree : ∀ i, ∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < σ i x ↔ 0 < σ (i + 1) x))
    {i : ℕ} {x : X} (hi : x ∈ P i \ R) : x ∈ chainPos R P σ ↔ 0 < σ i x := by
  constructor
  · intro hx
    obtain ⟨j, hj, hσ⟩ := mem_iUnion.1 hx
    exact (chain_sign_compat hfar hagree hi hj).2 hσ
  · intro h
    exact mem_iUnion.2 ⟨i, hi, h⟩

theorem mem_chainNeg_iff {R : Set X} {P : ℕ → Set X} {σ : ℕ → X → ℝ}
    (hσ0 : ∀ i, ∀ x ∈ P i \ R, σ i x ≠ 0)
    (hfar : ∀ i j, i + 2 ≤ j → Disjoint (P i) (P j))
    (hagree : ∀ i, ∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < σ i x ↔ 0 < σ (i + 1) x))
    {i : ℕ} {x : X} (hi : x ∈ P i \ R) : x ∈ chainNeg R P σ ↔ σ i x < 0 := by
  have key : ∀ j, x ∈ P j \ R → (σ j x < 0 ↔ σ i x < 0) := by
    intro j hj
    have h := chain_sign_compat hfar hagree hi hj
    have h1 := hσ0 i x hi
    have h2 := hσ0 j x hj
    constructor
    · intro hn
      rcases h1.lt_or_gt with h1 | h1
      · exact h1
      · exact absurd (h.1 h1) hn.not_gt
    · intro hn
      rcases h2.lt_or_gt with h2 | h2
      · exact h2
      · exact absurd (h.2 h2) hn.not_gt
  constructor
  · intro hx
    obtain ⟨j, hj, hσ⟩ := mem_iUnion.1 hx
    exact (key j hj).1 hσ
  · intro h
    exact mem_iUnion.2 ⟨i, hi, h⟩

/-- **L6.** A chain of open pieces whose side functions are continuous and nonvanishing off
the closed set `R`, with far pieces disjoint and consecutive side functions agreeing in sign,
yields an open partition `chainNeg ⊔ chainPos` of `(⋃ i, P i) \ R`. -/
theorem sidePartition_of_chain [TopologicalSpace X] {R : Set X} (hR : IsClosed R) {P : ℕ → Set X}
    {σ : ℕ → X → ℝ}
    (hPo : ∀ i, IsOpen (P i)) (hσc : ∀ i, ContinuousOn (σ i) (P i \ R))
    (hσ0 : ∀ i, ∀ x ∈ P i \ R, σ i x ≠ 0)
    (hfar : ∀ i j, i + 2 ≤ j → Disjoint (P i) (P j))
    (hagree : ∀ i, ∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < σ i x ↔ 0 < σ (i + 1) x)) :
    IsOpen (chainNeg R P σ) ∧ IsOpen (chainPos R P σ) ∧
      Disjoint (chainNeg R P σ) (chainPos R P σ) ∧
      chainNeg R P σ ∪ chainPos R P σ = (⋃ i, P i) \ R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun i =>
      (hσc i).isOpen_inter_preimage ((hPo i).sdiff hR) isOpen_Iio
  · exact isOpen_iUnion fun i =>
      (hσc i).isOpen_inter_preimage ((hPo i).sdiff hR) isOpen_Ioi
  · refine Set.disjoint_left.2 fun x hxn hxp => ?_
    obtain ⟨i, hi, hσi⟩ := mem_iUnion.1 hxn
    exact ((mem_chainPos_iff hfar hagree hi).1 hxp).not_gt hσi
  · ext x
    constructor
    · rintro (hx | hx) <;>
      · obtain ⟨i, hi, -⟩ := mem_iUnion.1 hx
        exact ⟨mem_iUnion.2 ⟨i, hi.1⟩, hi.2⟩
    · rintro ⟨hx, hxR⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rcases (hσ0 i x ⟨hi, hxR⟩).lt_or_gt with h | h
      · exact Or.inl (mem_iUnion.2 ⟨i, ⟨hi, hxR⟩, h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, ⟨hi, hxR⟩, h⟩)

end Chain

end Uniformization

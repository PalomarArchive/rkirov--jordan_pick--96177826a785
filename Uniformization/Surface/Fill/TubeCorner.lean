/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.BoundaryEntry

@[expose] public section

/-!
# The corner of the tube at the frontier point (design lemmas C1, C2, C3, L2)

The frontier circle `CZ` is parametrised by an *abstract* `1`-periodic `γ`
(`exists_end_collapse_of_rayCollar` quantifies over every such `γ`). No lemma relates `γ` to
a chart, and none is needed. Near `p = γ 0`, in the half-disk chart `ψ` of
`exists_halfdisk_chart`, the frontier is the vertical line `re = c` (`halfdisk_end_eq`).
So `u t := (ψ (γ t)).im` is continuous and injective near `0`, hence strictly monotone
(C2). The images of the two arcs `γ '' [0, ε]` and `γ '' [-ε, 0] = γ '' [1 - ε, 1]` are then
the two vertical segments from `ψ p` to `u ε` and to `u (-ε)`, which lie on opposite sides
of `y₀ = (ψ p).im` (C3). The corner box
`cornerBox c w (u ε) (u (-ε)) = [c - w, c] ×ℂ [[u ε, u (-ε)]]` meets the line `re = c`
exactly in these two arcs. L2 (`corner_facts`) turns this into the corner hypotheses of L1
(`tubeSetsOfSides`, `Fill/TubeSets.lean`).

* **C1** `injOn_Icc_symm_of_periodic`.
* **C2** `exists_gamma_vertical`.
* **C3** `image_gamma_Icc_eq` (any monotone subinterval), `gamma_side_pos`,
  `gamma_side_neg` (signs), and `image_Icc_one_sub_eq` (the `Γp` arc as `γ '' [-ε, 0]`).
* **L2** `corner_facts`, plus the helpers `cornerBox`, `cornerBox_subset_ball` and
  `halfdisk_corner_inputs`. The last derives the two chart inputs of C2 and L2 from the
  half-disk normal form.

## Interface and deviations from `TubeDataDesign.md`

* **C2** takes the frontier description as the hypothesis
  `hfr : ∀ z ∈ ball (ψ p) r, ψ.symm z ∈ CZ → z.re = c`. Only this direction is used.
  `halfdisk_corner_inputs` derives it from `halfdisk_end_eq`. It also takes
  `range γ ⊆ CZ` instead of `= CZ`. `hbtgt` is not needed.
* **C3** is stated for any `[a, b] ⊆ [-ε₀, ε₀]` on which `u` is monotone or antitone.
  It reads `ψ '' (γ '' Icc a b) = {z | z.re = c ∧ z.im ∈ uIcc (u a) (u b)}`. The design's two
  instances are `[0, ε]` and `[-ε, 0]`. The opposite-sides fact is `gamma_side_neg` at
  `t = -ε`.
* **L2** does not mention the chain pieces (`Rect_0`, the junction disks, flips), which do
  not exist yet. Instead it takes the *local description of the side partition* in an open
  chart set `O ⊇ cornerBox` as hypotheses, with `y₀ = (ψ p).im` and `um = (ψ (γ ε)).im`:
  - `hAside`/`hBside`: points of `A` (resp. `B`) over `O` satisfy
    `0 ≤ (im - y₀) (um - y₀)` (resp. `≤ 0`);
  - `hAin`/`hBin`: points over `O` with `re < c` and `(im - y₀)(um - y₀) > 0` (resp. `< 0`)
    are in `A` (resp. `B`);
  - `hRin`: points over `O` with `re < c` and `im = y₀` are in `R`;
  - `hZre`: near `p`, `Z`-points have `(ψ x).re ≤ c`.

  The wiring discharges these from "the only piece meeting `ψ.symm '' O` is `Rect_0`", with
  `O ∩ {re < c} ⊆ Rect_0` and the initial flip chosen so that the `A`-half of `Rect_0` is
  `{(im - y₀)(um - y₀) > 0}`. So the `A`/`m` side is the side of `γ '' [0, ε]`.
* L2 proves `closure A ∩ Γp ⊆ {p}` (without `N`), which implies L1's `hAΓ` by
  `closure_mono inter_subset_left`. `hΓmA`/`hΓpB` hold for every `N ⊇ Q`.
-/

open Set Metric Topology Filter Function

namespace Uniformization

open Rado

section Corner

variable {X : Type*} [TopologicalSpace X]

/-! ## C1: injectivity on a symmetric interval -/

omit [TopologicalSpace X] in
/-- **C1.**  A `1`-periodic map injective on `[0, 1)` is injective on `[-a, a]` for
`a < 1/2`: shift the negative parameters by `+1` into `[1 - a, 1)`. -/
theorem injOn_Icc_symm_of_periodic {γ : ℝ → X} (hγp : Periodic γ 1)
    (hγi : InjOn γ (Ico (0 : ℝ) 1)) {a : ℝ} (ha : a < 1 / 2) : InjOn γ (Icc (-a) a) := by
  have hγ' : ∀ u, γ (u + 1) = γ u := fun u => hγp u
  intro s hs t ht hst
  rcases lt_or_ge s 0 with hs0 | hs0 <;> rcases lt_or_ge t 0 with ht0 | ht0
  · have := hγi (show s + 1 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith⟩)
      (show t + 1 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith⟩)
      (by rw [hγ', hγ', hst])
    linarith
  · have := hγi (show s + 1 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith⟩)
      (show t ∈ Ico (0 : ℝ) 1 from ⟨ht0, by linarith [ht.2]⟩) (by rw [hγ', hst])
    linarith [hs.1, ht.2]
  · have := hγi (show s ∈ Ico (0 : ℝ) 1 from ⟨hs0, by linarith [hs.2]⟩)
      (show t + 1 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith⟩) (by rw [hγ', hst])
    linarith [ht.1, hs.2]
  · exact hγi (show s ∈ Ico (0 : ℝ) 1 from ⟨hs0, by linarith [hs.2]⟩)
      (show t ∈ Ico (0 : ℝ) 1 from ⟨ht0, by linarith [ht.2]⟩) hst

/-! ## C2: `γ` is vertical and monotone near `0` -/

/-- **C2.**  Near `p = γ 0`, in a chart `ψ` in which the circle `CZ` is the vertical line
`re = c` on `ball (ψ p) r`, the parametrisation `γ` runs along that line: for small `|t|`,
`γ t` is in the chart and `ψ (γ t)` lies in the (arbitrarily small) ball of radius `r'`
with real part `c`.  Its imaginary part `u t = (ψ (γ t)).im` is strictly monotone or strictly
antitone on `[-ε₀, ε₀]` (continuous + injective, by C1). -/
theorem exists_gamma_vertical {CZ : Set X} {γ : ℝ → X} {p : X}
    (hγc : Continuous γ) (hγp : Periodic γ 1) (hγr : range γ ⊆ CZ)
    (hγi : InjOn γ (Ico (0 : ℝ) 1)) (hp : γ 0 = p)
    {ψ : OpenPartialHomeomorph X ℂ} {r c : ℝ} (hpψ : p ∈ ψ.source)
    (hfr : ∀ z ∈ ball (ψ p) r, ψ.symm z ∈ CZ → z.re = c)
    {r' : ℝ} (hr' : 0 < r') (hr'r : r' ≤ r) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) (1 / 2),
      (∀ t ∈ Icc (-ε₀) ε₀, γ t ∈ ψ.source ∧ ψ (γ t) ∈ ball (ψ p) r' ∧ (ψ (γ t)).re = c) ∧
      (StrictMonoOn (fun t => (ψ (γ t)).im) (Icc (-ε₀) ε₀) ∨
        StrictAntiOn (fun t => (ψ (γ t)).im) (Icc (-ε₀) ε₀)) := by
  set U : Set X := ψ.source ∩ ψ ⁻¹' ball (ψ p) r' with hU
  have hUo : IsOpen U := ψ.isOpen_inter_preimage isOpen_ball
  have h0 : (0 : ℝ) ∈ γ ⁻¹' U := by
    show γ 0 ∈ U; rw [hp]; exact ⟨hpψ, mem_ball_self hr'⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hUo.preimage hγc) 0 h0
  set ε₀ := min (δ / 2) (1 / 4) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀δ : ε₀ ≤ δ / 2 := min_le_left _ _
  have hε₀q : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hmemU : ∀ t ∈ Icc (-ε₀) ε₀, γ t ∈ U := fun t ht => hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hfact : ∀ t ∈ Icc (-ε₀) ε₀,
      γ t ∈ ψ.source ∧ ψ (γ t) ∈ ball (ψ p) r' ∧ (ψ (γ t)).re = c := by
    intro t ht
    obtain ⟨hs, hb⟩ := hmemU t ht
    refine ⟨hs, hb, hfr _ (ball_subset_ball hr'r hb) ?_⟩
    rw [ψ.left_inv hs]; exact hγr ⟨t, rfl⟩
  refine ⟨ε₀, ⟨hε₀pos, by linarith⟩, hfact, ?_⟩
  have hcont : ContinuousOn (fun t => (ψ (γ t)).im) (Icc (-ε₀) ε₀) :=
    Complex.continuous_im.comp_continuousOn
      (ψ.continuousOn.comp hγc.continuousOn fun t ht => (hfact t ht).1)
  have hinj : InjOn (fun t => (ψ (γ t)).im) (Icc (-ε₀) ε₀) := by
    intro s hs t ht hst
    have hψ : ψ (γ s) = ψ (γ t) :=
      Complex.ext (by rw [(hfact s hs).2.2, (hfact t ht).2.2]) hst
    have hγst : γ s = γ t := ψ.injOn (hfact s hs).1 (hfact t ht).1 hψ
    exact injOn_Icc_symm_of_periodic hγp hγi (by linarith : ε₀ < 1 / 2) hs ht hγst
  exact hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinj

/-! ## C3: the arcs in the chart -/

/-- **C3 (arc images).**  On an interval `[a, b]` where `γ` stays in the chart on the line
`re = c` and `u = im ∘ ψ ∘ γ` is monotone or antitone, the chart image of the arc
`γ '' [a, b]` is the vertical segment from `u a` to `u b`. -/
theorem image_gamma_Icc_eq {γ : ℝ → X} (hγc : Continuous γ) {ψ : OpenPartialHomeomorph X ℂ}
    {c a b : ℝ} (hab : a ≤ b) (hsrc : ∀ t ∈ Icc a b, γ t ∈ ψ.source)
    (hre : ∀ t ∈ Icc a b, (ψ (γ t)).re = c)
    (hmono : MonotoneOn (fun t => (ψ (γ t)).im) (Icc a b) ∨
      AntitoneOn (fun t => (ψ (γ t)).im) (Icc a b)) :
    ψ '' (γ '' Icc a b) = {z | z.re = c ∧ z.im ∈ uIcc (ψ (γ a)).im (ψ (γ b)).im} := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨hre t ht, ?_⟩
    rcases hmono with h | h
    · exact mem_uIcc_of_le (h ha ht ht.1) (h ht hb ht.2)
    · exact mem_uIcc_of_ge (h ht hb ht.2) (h ha ht ht.1)
  · rintro ⟨hzre, hzim⟩
    have hcont : ContinuousOn (fun t => (ψ (γ t)).im) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact Complex.continuous_im.comp_continuousOn
        (ψ.continuousOn.comp hγc.continuousOn fun t ht => hsrc t ht)
    obtain ⟨t, ht, hut⟩ := intermediate_value_uIcc hcont hzim
    rw [uIcc_of_le hab] at ht
    exact ⟨γ t, ⟨t, ht, rfl⟩, Complex.ext (by rw [hre t ht, hzre]) hut⟩

/-- **C3 (signs, `t > 0`).**  With `u` strictly monotone or antitone on `[-ε, ε]`, every
`u t` with `t > 0` lies on the same side of `u 0` as `u ε`. -/
theorem gamma_side_pos {u : ℝ → ℝ} {ε : ℝ}
    (hmono : StrictMonoOn u (Icc (-ε) ε) ∨ StrictAntiOn u (Icc (-ε) ε))
    {t : ℝ} (ht : t ∈ Icc (-ε) ε) (htpos : 0 < t) :
    0 < (u t - u 0) * (u ε - u 0) := by
  have hε : 0 < ε := lt_of_lt_of_le htpos ht.2
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hεm : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  rcases hmono with h | h
  · exact mul_pos (sub_pos.mpr (h h0 ht htpos)) (sub_pos.mpr (h h0 hεm hε))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (h h0 ht htpos)) (sub_neg.mpr (h h0 hεm hε))

/-- **C3 (signs, `t < 0`).**  With `u` strictly monotone or antitone on `[-ε, ε]`, every
`u t` with `t < 0` lies on the opposite side of `u 0` from `u ε`.  At `t = -ε` this says the
two arcs `γ '' [0, ε]` and `γ '' [-ε, 0]` leave `ψ p` in opposite vertical directions. -/
theorem gamma_side_neg {u : ℝ → ℝ} {ε : ℝ}
    (hmono : StrictMonoOn u (Icc (-ε) ε) ∨ StrictAntiOn u (Icc (-ε) ε))
    {t : ℝ} (ht : t ∈ Icc (-ε) ε) (htneg : t < 0) :
    (u t - u 0) * (u ε - u 0) < 0 := by
  have hε : 0 < ε := by linarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hεm : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  rcases hmono with h | h
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (h ht h0 htneg)) (sub_pos.mpr (h h0 hεm hε))
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (h ht h0 htneg)) (sub_neg.mpr (h h0 hεm hε))

omit [TopologicalSpace X] in
/-- **C3 (the plus arc).**  By periodicity, `γ '' [1 - ε, 1] = γ '' [-ε, 0]`. -/
theorem image_Icc_one_sub_eq {γ : ℝ → X} (hγp : Periodic γ 1) (ε : ℝ) :
    γ '' Icc (1 - ε) 1 = γ '' Icc (-ε) 0 := by
  have h : Icc (1 - ε) 1 = (fun x => x + 1) '' Icc (-ε) 0 := by
    rw [image_add_const_Icc]; congr 1 <;> ring
  rw [h, image_image]
  exact image_congr fun x _ => hγp x

/-! ## L2: the corner box -/

/-- **The closed corner box** `[c - w, c] ×ℂ [[y₁, y₂]]` in a chart. -/
def cornerBox (c w y₁ y₂ : ℝ) : Set ℂ := Icc (c - w) c ×ℂ uIcc y₁ y₂

theorem isCompact_cornerBox (c w y₁ y₂ : ℝ) : IsCompact (cornerBox c w y₁ y₂) :=
  isCompact_Icc.reProdIm isCompact_uIcc

/-- The corner box lies in a ball about a point of its right edge, when its heights are
close to that point. -/
theorem cornerBox_subset_ball {c w y₁ y₂ ρ : ℝ} {z₀ : ℂ} (hz₀ : z₀.re = c)
    (h₁ : |y₁ - z₀.im| < ρ) (h₂ : |y₂ - z₀.im| < ρ) :
    cornerBox c w y₁ y₂ ⊆ ball z₀ (w + ρ) := by
  intro z hz
  replace hz := Complex.mem_reProdIm.mp hz
  rw [mem_ball, dist_eq_norm]
  have hre : |(z - z₀).re| ≤ w := by
    rw [Complex.sub_re, hz₀, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]
  have him : |(z - z₀).im| < ρ := by
    rw [Complex.sub_im]
    rw [abs_lt] at h₁ h₂ ⊢
    rcases mem_uIcc.mp hz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ‖z - z₀‖ ≤ |(z - z₀).re| + |(z - z₀).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < w + ρ := by linarith

/-- A point `z₀` of the right edge `re = c` of the corner box is a limit, from the left,
of box points over `O`; if the hypothesis `hin` puts the horizontal line through `z₀` (left of
`re = c`) into `A`, then `ψ.symm z₀ ∈ closure (A ∩ N)` for every `N ⊇ ψ.symm '' box`. -/
theorem mem_closure_of_cornerBox_edge {A N : Set X} {ψ : OpenPartialHomeomorph X ℂ}
    {c w y₁ y₂ : ℝ} {O : Set ℂ} {z₀ : ℂ} (hw : 0 < w) (hz₀ : z₀ ∈ cornerBox c w y₁ y₂)
    (hz₀re : z₀.re = c) (hKO : cornerBox c w y₁ y₂ ⊆ O) (hOtgt : O ⊆ ψ.target)
    (hin : ∀ z ∈ O, z.re < c → z.im = z₀.im → ψ.symm z ∈ A)
    (hQN : ψ.symm '' cornerBox c w y₁ y₂ ⊆ N) : ψ.symm z₀ ∈ closure (A ∩ N) := by
  have hz₀tgt : z₀ ∈ ψ.target := hOtgt (hKO hz₀)
  have hcont : ContinuousAt ψ.symm z₀ := ψ.continuousAt_symm hz₀tgt
  have hlim : Tendsto (fun s : ℝ => z₀ - (s : ℂ)) (𝓝[>] 0) (𝓝 z₀) := by
    have hc : Continuous (fun s : ℝ => z₀ - (s : ℂ)) :=
      continuous_const.sub Complex.continuous_ofReal
    have h0 := hc.tendsto (0 : ℝ)
    simp only [Complex.ofReal_zero, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (hcont.tendsto.comp hlim) ?_
  filter_upwards [Ioo_mem_nhdsGT hw] with s hs
  have hz₀' := Complex.mem_reProdIm.mp hz₀
  have hzK : z₀ - (s : ℂ) ∈ cornerBox c w y₁ y₂ := by
    refine Complex.mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hs.2]
    · simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hs.1]
    · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hz₀'.2
  refine ⟨hin _ (hKO hzK) ?_ ?_, hQN ⟨_, hzK, rfl⟩⟩
  · simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hs.1]
  · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]

/-- **L2 (corner facts).**  Let `γ` run along the line `re = c` of a chart `ψ` near `p = γ 0`,
with `u = im ∘ ψ ∘ γ` strictly monotone or antitone on `[-ε, ε]` (C2).  Let
`Q := ψ.symm '' cornerBox c w (u ε) (u (-ε))` be the corner box, contained in an open
`O ⊆ ψ.target` over which the side partition `A, B` and the ray `R` have the half-plane
description `hAside … hRin` (with `y₀ = (ψ p).im`, `um = u ε`).  Then `Q` supplies all
corner hypotheses of L1 (`tubeSetsOfSides`):

1. `Q` is compact;
2. `Q` contains the circle arc `γ '' [-ε, ε]`;
3. `Q ⊆ A ∪ B ∪ R ∪ (Γm ∪ Γp)`, with `Γm = γ '' [0, ε]`, `Γp = γ '' [1 - ε, 1]`;
4. `closure A ∩ Γp ⊆ {p}`;
5. `closure B ∩ Γm ⊆ {p}`;
6. `Γm \ {p} ⊆ closure (A ∩ N)` for every `N ⊇ Q`;
7. `Γp \ {p} ⊆ closure (B ∩ N)` for every `N ⊇ Q`;
8. near `p`, every point of `Z` is in `Q`. -/
theorem corner_facts [T2Space X] {Z A B R : Set X} {γ : ℝ → X} {p : X}
    (hγc : Continuous γ) (hγp : Periodic γ 1) (hp : γ 0 = p)
    {ψ : OpenPartialHomeomorph X ℂ} {c ε w : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hsrc : ∀ t ∈ Icc (-ε) ε, γ t ∈ ψ.source)
    (hre : ∀ t ∈ Icc (-ε) ε, (ψ (γ t)).re = c)
    (hmono : StrictMonoOn (fun t => (ψ (γ t)).im) (Icc (-ε) ε) ∨
      StrictAntiOn (fun t => (ψ (γ t)).im) (Icc (-ε) ε))
    {O : Set ℂ} (hOo : IsOpen O) (hOtgt : O ⊆ ψ.target)
    (hKO : cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im ⊆ O)
    (hZre : ∀ᶠ x in 𝓝 p, x ∈ Z → (ψ x).re ≤ c)
    (hAside : ∀ z ∈ O, ψ.symm z ∈ A →
      0 ≤ (z.im - (ψ p).im) * ((ψ (γ ε)).im - (ψ p).im))
    (hBside : ∀ z ∈ O, ψ.symm z ∈ B →
      (z.im - (ψ p).im) * ((ψ (γ ε)).im - (ψ p).im) ≤ 0)
    (hAin : ∀ z ∈ O, z.re < c →
      0 < (z.im - (ψ p).im) * ((ψ (γ ε)).im - (ψ p).im) → ψ.symm z ∈ A)
    (hBin : ∀ z ∈ O, z.re < c →
      (z.im - (ψ p).im) * ((ψ (γ ε)).im - (ψ p).im) < 0 → ψ.symm z ∈ B)
    (hRin : ∀ z ∈ O, z.re < c → z.im = (ψ p).im → ψ.symm z ∈ R) :
    IsCompact (ψ.symm '' cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im) ∧
    γ '' Icc (-ε) ε ⊆ ψ.symm '' cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im ∧
    ψ.symm '' cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im ⊆
      A ∪ B ∪ R ∪ (γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1) ∧
    closure A ∩ γ '' Icc (1 - ε) 1 ⊆ {p} ∧
    closure B ∩ γ '' Icc 0 ε ⊆ {p} ∧
    (∀ N : Set X, ψ.symm '' cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im ⊆ N →
      γ '' Icc 0 ε \ {p} ⊆ closure (A ∩ N)) ∧
    (∀ N : Set X, ψ.symm '' cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im ⊆ N →
      γ '' Icc (1 - ε) 1 \ {p} ⊆ closure (B ∩ N)) ∧
    (∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ ψ.symm '' cornerBox c w (ψ (γ ε)).im (ψ (γ (-ε))).im) := by
  set y₀ : ℝ := (ψ p).im with hy₀
  set um : ℝ := (ψ (γ ε)).im with hum
  set up : ℝ := (ψ (γ (-ε))).im with hup
  set K : Set ℂ := cornerBox c w um up with hK
  have hε0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hεm : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  have hεn : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
  have hpsrc : p ∈ ψ.source := hp ▸ hsrc 0 hε0
  have hpc : (ψ p).re = c := hp ▸ hre 0 hε0
  -- signs
  have hsign_pos : ∀ t ∈ Icc (-ε) ε, 0 < t → 0 < ((ψ (γ t)).im - y₀) * (um - y₀) :=
    fun t ht h => by
      have := gamma_side_pos hmono ht h
      simp only [hp] at this
      exact this
  have hsign_neg : ∀ t ∈ Icc (-ε) ε, t < 0 → ((ψ (γ t)).im - y₀) * (um - y₀) < 0 :=
    fun t ht h => by
      have := gamma_side_neg hmono ht h
      simp only [hp] at this
      exact this
  have humy : um - y₀ ≠ 0 := by
    intro h; have := hsign_pos ε hεm hε; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hopp : (up - y₀) * (um - y₀) < 0 := hsign_neg (-ε) hεn (by linarith)
  have hupy : up - y₀ ≠ 0 := by
    intro h; rw [h, zero_mul] at hopp; exact lt_irrefl _ hopp
  -- the arc lies in the box
  have hKarc : ∀ t ∈ Icc (-ε) ε, ψ (γ t) ∈ K := by
    intro t ht
    refine Complex.mem_reProdIm.mpr ⟨⟨by rw [hre t ht]; linarith, (hre t ht).le⟩, ?_⟩
    rcases hmono with h | h
    · exact mem_uIcc_of_ge (h.monotoneOn hεn ht ht.1) (h.monotoneOn ht hεm ht.2)
    · exact mem_uIcc_of_le (h.antitoneOn ht hεm ht.2) (h.antitoneOn hεn ht ht.1)
  have hQarc : ∀ t ∈ Icc (-ε) ε, γ t ∈ ψ.symm '' K := fun t ht =>
    ⟨ψ (γ t), hKarc t ht, ψ.left_inv (hsrc t ht)⟩
  have hΓp : γ '' Icc (1 - ε) 1 = γ '' Icc (-ε) 0 := image_Icc_one_sub_eq hγp ε
  -- surjectivity of the arcs onto the vertical segments
  have hsurj : ∀ a b, -ε ≤ a → a ≤ b → b ≤ ε → ∀ z : ℂ, z.re = c →
      z.im ∈ uIcc (ψ (γ a)).im (ψ (γ b)).im → ψ.symm z ∈ γ '' Icc a b := by
    intro a b ha hab hb z hzre hzim
    have hsub : Icc a b ⊆ Icc (-ε) ε := Icc_subset_Icc ha hb
    have heq := image_gamma_Icc_eq hγc hab (fun t ht => hsrc t (hsub ht))
      (fun t ht => hre t (hsub ht))
      (hmono.imp (fun h => h.monotoneOn.mono hsub) (fun h => h.antitoneOn.mono hsub))
    have hz : z ∈ ψ '' (γ '' Icc a b) := by rw [heq]; exact ⟨hzre, hzim⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
    rw [ψ.left_inv (hsrc t (hsub ht))]
    exact ⟨t, ht, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. compactness
    exact (isCompact_cornerBox c w um up).image_of_continuousOn
      (ψ.continuousOn_symm.mono (hKO.trans hOtgt))
  · -- 2. the arc is in `Q`
    rintro _ ⟨t, ht, rfl⟩
    exact hQarc t ht
  · -- 3. covering of `Q`
    rintro _ ⟨z, hz, rfl⟩
    have hz' := Complex.mem_reProdIm.mp hz
    have hzO : z ∈ O := hKO hz
    rcases eq_or_lt_of_le hz'.1.2 with heq | hlt
    · right
      rcases uIcc_subset_uIcc_union_uIcc (b := y₀) hz'.2 with h | h
      · left
        refine hsurj 0 ε (by linarith) hε.le le_rfl z heq ?_
        rw [hp, uIcc_comm]; exact h
      · right
        rw [hΓp]
        refine hsurj (-ε) 0 le_rfl (by linarith) hε.le z heq ?_
        rw [hp, uIcc_comm]; exact h
    · left
      rcases lt_trichotomy ((z.im - y₀) * (um - y₀)) 0 with hneg | hzero | hpos
      · exact Or.inl (Or.inr (hBin z hzO hlt hneg))
      · have him : z.im = y₀ := by
          rcases mul_eq_zero.mp hzero with h | h
          · linarith
          · exact absurd h humy
        exact Or.inr (hRin z hzO hlt him)
      · exact Or.inl (Or.inl (hAin z hzO hlt hpos))
  · -- 4. `closure A` meets `Γp` only at `p`
    rintro x ⟨hxA, hxΓ⟩
    rw [hΓp] at hxΓ
    obtain ⟨t, ht, rfl⟩ := hxΓ
    rcases eq_or_lt_of_le ht.2 with h0 | hneg
    · rw [h0, hp]; rfl
    · exfalso
      have htI : t ∈ Icc (-ε) ε := ⟨ht.1, by linarith⟩
      set V : Set X := ψ.source ∩ ψ ⁻¹' (O ∩ {z : ℂ | (z.im - y₀) * (um - y₀) < 0})
      have hVo : IsOpen V := ψ.isOpen_inter_preimage
        (hOo.inter (isOpen_lt (by fun_prop) continuous_const))
      have hxV : γ t ∈ V := ⟨hsrc t htI, hKO (hKarc t htI), hsign_neg t htI hneg⟩
      obtain ⟨y, hyV, hyA⟩ := mem_closure_iff.mp hxA V hVo hxV
      have := hAside (ψ y) hyV.2.1 (by rw [ψ.left_inv hyV.1]; exact hyA)
      have h3 : ((ψ y).im - y₀) * (um - y₀) < 0 := hyV.2.2
      linarith
  · -- 5. `closure B` meets `Γm` only at `p`
    rintro x ⟨hxB, ⟨t, ht, rfl⟩⟩
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, hp]; rfl
    · exfalso
      have htI : t ∈ Icc (-ε) ε := ⟨by linarith, ht.2⟩
      set V : Set X := ψ.source ∩ ψ ⁻¹' (O ∩ {z : ℂ | 0 < (z.im - y₀) * (um - y₀)})
      have hVo : IsOpen V := ψ.isOpen_inter_preimage
        (hOo.inter (isOpen_lt continuous_const (by fun_prop)))
      have hxV : γ t ∈ V := ⟨hsrc t htI, hKO (hKarc t htI), hsign_pos t htI hpos⟩
      obtain ⟨y, hyV, hyB⟩ := mem_closure_iff.mp hxB V hVo hxV
      have := hBside (ψ y) hyV.2.1 (by rw [ψ.left_inv hyV.1]; exact hyB)
      have h3 : 0 < ((ψ y).im - y₀) * (um - y₀) := hyV.2.2
      linarith
  · -- 6. `Γm \ {p}` is approached from the `A`-side inside `Q`
    intro N hQN
    rintro x ⟨⟨t, ht, rfl⟩, hxp⟩
    have htpos : 0 < t := lt_of_le_of_ne ht.1 fun h => hxp (by rw [← h, hp]; rfl)
    have htI : t ∈ Icc (-ε) ε := ⟨by linarith [ht.1], ht.2⟩
    have hx := mem_closure_of_cornerBox_edge (A := A) (N := N) (c := c) (w := w) (y₁ := um)
      (y₂ := up) hw (hKarc t htI) (hre t htI) hKO hOtgt
      (fun z hzO hzre him => hAin z hzO hzre (by rw [him]; exact hsign_pos t htI htpos)) hQN
    rwa [ψ.left_inv (hsrc t htI)] at hx
  · -- 7. `Γp \ {p}` is approached from the `B`-side inside `Q`
    intro N hQN
    rintro x ⟨hxΓ, hxp⟩
    rw [hΓp] at hxΓ
    obtain ⟨t, ht, rfl⟩ := hxΓ
    have htneg : t < 0 := lt_of_le_of_ne ht.2 fun h => hxp (by rw [h, hp]; rfl)
    have htI : t ∈ Icc (-ε) ε := ⟨ht.1, by linarith [ht.2]⟩
    have hx := mem_closure_of_cornerBox_edge (A := B) (N := N) (c := c) (w := w) (y₁ := um)
      (y₂ := up) hw (hKarc t htI) (hre t htI) hKO hOtgt
      (fun z hzO hzre him => hBin z hzO hzre (by rw [him]; exact hsign_neg t htI htneg)) hQN
    rwa [ψ.left_inv (hsrc t htI)] at hx
  · -- 8. near `p`, `Z` lies in `Q`
    set κ := min w (min |um - y₀| |up - y₀|) with hκdef
    have hκ : 0 < κ :=
      lt_min hw (lt_min (abs_pos.mpr humy) (abs_pos.mpr hupy))
    have hκw : κ ≤ w := min_le_left _ _
    have hκm : κ ≤ |um - y₀| := (min_le_right _ _).trans (min_le_left _ _)
    have hκp : κ ≤ |up - y₀| := (min_le_right _ _).trans (min_le_right _ _)
    have hball : ∀ z ∈ ball (ψ p) κ, z.re ≤ c → z ∈ K := by
      intro z hz hzc
      have hd : ‖z - ψ p‖ < κ := by rwa [mem_ball, dist_eq_norm] at hz
      have hre' : |z.re - c| < κ := by
        have := Complex.abs_re_le_norm (z - ψ p)
        rw [Complex.sub_re, hpc] at this; linarith
      have him' : |z.im - y₀| < κ := by
        have := Complex.abs_im_le_norm (z - ψ p)
        rw [Complex.sub_im] at this; linarith
      rw [abs_lt] at hre' him'
      refine Complex.mem_reProdIm.mpr ⟨⟨by linarith, hzc⟩, ?_⟩
      rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_neg h2] at hκm; rw [abs_of_pos h1] at hκp
        exact mem_uIcc_of_le (by linarith) (by linarith)
      · rw [abs_of_pos h2] at hκm; rw [abs_of_neg h1] at hκp
        exact mem_uIcc_of_ge (by linarith) (by linarith)
    have hnb : ψ.source ∩ ψ ⁻¹' ball (ψ p) κ ∈ 𝓝 p :=
      (ψ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpsrc, mem_ball_self hκ⟩
    filter_upwards [hZre, hnb] with x hxZ hx hxZmem
    exact ⟨ψ x, hball _ hx.2 (hxZ hxZmem), ψ.left_inv hx.1⟩

end Corner

section HalfDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Chart inputs from the half-disk normal form.**  For the half-disk chart of
`exists_halfdisk_chart` (as stored in `AnchoredRayData`) at a frontier point `p` of the end
`Z = connectedComponentIn (closure V)ᶜ x₀`, the frontier `frontier Z` is the line `re = c` on
the model ball (the input `hfr` of `exists_gamma_vertical`), and near `p` the end lies in
`re ≤ c` (the input `hZre` of `corner_facts`). -/
theorem halfdisk_corner_inputs {V : Set X} {c r : ℝ} {p x₀ : X}
    {ψ : OpenPartialHomeomorph X ℂ} (hr : 0 < r) (hpψ : p ∈ ψ.source)
    (hbtgt : ball (ψ p) r ⊆ ψ.target)
    (hclos : ∀ z ∈ ball (ψ p) r, (ψ.symm z ∈ closure V ↔ c ≤ z.re))
    (hpZ : p ∈ frontier (connectedComponentIn (closure V)ᶜ x₀)) :
    (∀ z ∈ ball (ψ p) r,
      ψ.symm z ∈ frontier (connectedComponentIn (closure V)ᶜ x₀) → z.re = c) ∧
    (∀ᶠ x in 𝓝 p, x ∈ connectedComponentIn (closure V)ᶜ x₀ → (ψ x).re ≤ c) := by
  obtain ⟨hZiff, hFiff⟩ := halfdisk_end_eq hr hpψ hbtgt hclos hpZ
  refine ⟨fun z hz h => (hFiff z hz).mp h, ?_⟩
  have hnb : ψ.source ∩ ψ ⁻¹' ball (ψ p) r ∈ 𝓝 p :=
    (ψ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hpψ, mem_ball_self hr⟩
  filter_upwards [hnb] with x hx hxZ
  exact ((hZiff (ψ x) hx.2).mp (by rw [ψ.left_inv hx.1]; exact hxZ)).le

end HalfDisk

end Uniformization

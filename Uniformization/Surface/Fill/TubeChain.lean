/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.AnchoredRay
public import Uniformization.Surface.Fill.PolarSide

@[expose] public section

/-!
# The chain of tube pieces: generic tools, chart coordinates, junction disks

First half of design lemmas L7–L9 of `Uniformization/TubeDataDesign.md`.  The assembly
(L8 choices, overlaps L7, the corner and the final wiring L10) is in `Fill/TubeBuild.lean`.

## Generic tools

* `interleave f g` — the sequence `f 0, g 0, f 1, g 1, …`; the chain of pieces is
  `interleave Rect J'` (rectangles at even, junction disks at odd indices).
* `exists_chain_flips` (**L9**) — given a dichotomy "agree or anti-agree" on every
  consecutive overlap, signs `s i = ±1` (with prescribed `s 0`) making `s i * raw i` agree in
  sign on every consecutive overlap.  This is the input `hagree` of `sidePartition_of_chain`.
* `exists_halfGap_open` (**L8a**) — the half-gap trick in a metrizable space: compact cores
  `K i` avoiding closed sets `E i` get open neighbourhoods `T i` avoiding `E i`, and pairwise
  disjoint whenever each core lies in the other's `E`.
* `exists_rect_width` — a straight chart segment inside an open set `U` has a closed chart
  rectangle around it inside `U`.

## Chart coordinates along the anchored ray

For segment `n` (chart `e n`, endpoints `a n`, `b n`) the affine coordinate
`rc n w = (w - a n) / (b n - a n)` sends the segment to `[0, 1] ⊆ ℝ`; its inverse is
`toC n z = a n + z (b n - a n)`, and `pt n z = (e n).symm (toC n z)`.  The junction point is
`q n = pt n 1 = pt (n + 1) 0`, and `zeta n x = 1 - rc n (e n x)` is the coordinate centred at
`q n` in which segment `n` arrives along `[0, 1]`.

## Junction disks

`Junction d n` packages the polar side function of `polar_side` (L4) at `q n`, read in chart
`e n` through `zeta n`: a radius `ρ < 1/2`, a time `t₁ ≤ 1/2` with segment `n + 1` inside the
disk `J n ρ = {‖zeta n x‖ < ρ}` up to time `t₁`, and `σJ` whose zero set on the slit disk is
exactly segment `n + 1`, so that `J n ρ \ ray` is `{zeta ∈ slitDisk ρ, σJ ∘ zeta ≠ 0}`.
`exists_junction` builds one inside any open neighbourhood `G` of `q n` that misses the
segments other than `n`, `n + 1`.  This is where L3 (`transition_radial_strictMonoOn`) and the
hypothesis `hoff` of L4 are discharged; `hoff` comes from `hadj` and injectivity of the chart.
-/

open Set Metric Topology Filter Function

noncomputable section

namespace Uniformization

open Rado

/-! ## Generic tools -/

section Generic

/-- The sequence `f 0, g 0, f 1, g 1, …`. -/
def interleave {α : Type*} (f g : ℕ → α) (i : ℕ) : α :=
  if i % 2 = 0 then f (i / 2) else g (i / 2)

@[simp] theorem interleave_two_mul {α : Type*} (f g : ℕ → α) (n : ℕ) :
    interleave f g (2 * n) = f n := by
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  simp only [interleave, h1, h2, ite_true]

@[simp] theorem interleave_two_mul_add_one {α : Type*} (f g : ℕ → α) (n : ℕ) :
    interleave f g (2 * n + 1) = g n := by
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [interleave, h1, h2, ite_false]

theorem neg_iff_neg_of_pos_iff_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ↔ 0 < b) :
    a < 0 ↔ b < 0 := by
  constructor
  · intro h'
    rcases hb.lt_or_gt with hb' | hb'
    · exact hb'
    · exact absurd (h.2 hb') h'.not_gt
  · intro h'
    rcases ha.lt_or_gt with ha' | ha'
    · exact ha'
    · exact absurd (h.1 ha') h'.not_gt

theorem neg_iff_pos_of_pos_iff_neg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ↔ b < 0) :
    a < 0 ↔ 0 < b := by
  constructor
  · intro h'
    rcases hb.lt_or_gt with hb' | hb'
    · exact absurd (h.2 hb') h'.not_gt
    · exact hb'
  · intro h'
    rcases ha.lt_or_gt with ha' | ha'
    · exact ha'
    · exact absurd (h.1 ha') h'.not_gt

/-- Swapping the roles in the anti-agreement clause of `sign_dichotomy`. -/
theorem pos_iff_neg_comm {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ↔ b < 0) :
    0 < b ↔ a < 0 :=
  (neg_iff_pos_of_pos_iff_neg ha hb h).symm

/-- **L9 (flips).**  If on every consecutive overlap the raw side functions either agree or
anti-agree in sign, signs `s i = ±1` with prescribed `s 0` make them agree. -/
theorem exists_chain_flips {X : Type*} {R : Set X} {P : ℕ → Set X} {raw : ℕ → X → ℝ}
    (hdich : ∀ i, (∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < raw i x ↔ 0 < raw (i + 1) x)) ∨
      (∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < raw i x ↔ raw (i + 1) x < 0)))
    (h0 : ∀ i, ∀ x ∈ P i \ R, raw i x ≠ 0) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    ∃ s : ℕ → ℝ, s 0 = s₀ ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, ∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < s i * raw i x ↔ 0 < s (i + 1) * raw (i + 1) x) := by
  classical
  let ag : ℕ → Prop := fun i => ∀ x ∈ (P i ∩ P (i + 1)) \ R, (0 < raw i x ↔ 0 < raw (i + 1) x)
  let s : ℕ → ℝ := fun i => Nat.rec s₀ (fun i si => if ag i then si else -si) i
  have hsucc : ∀ i, s (i + 1) = if ag i then s i else -s i := fun i => rfl
  have hpm : ∀ i, s i = 1 ∨ s i = -1 := by
    intro i
    induction i with
    | zero => exact hs₀
    | succ i ih =>
      rw [hsucc]
      split_ifs <;> rcases ih with h | h <;> simp [h]
  refine ⟨s, rfl, hpm, fun i x hx => ?_⟩
  have hne1 := h0 i x ⟨hx.1.1, hx.2⟩
  have hne2 := h0 (i + 1) x ⟨hx.1.2, hx.2⟩
  rw [hsucc]
  split_ifs with hag
  · have h := hag x hx
    rcases hpm i with hs | hs <;> rw [hs]
    · simpa using h
    · simp only [neg_one_mul, neg_pos]
      exact neg_iff_neg_of_pos_iff_pos hne1 hne2 h
  · have h := ((hdich i).resolve_left hag) x hx
    rcases hpm i with hs | hs <;> rw [hs]
    · simp only [one_mul, neg_one_mul, neg_pos]
      exact h
    · simp only [neg_one_mul, neg_neg, one_mul, neg_pos]
      exact neg_iff_pos_of_pos_iff_neg hne1 hne2 h

/-- **L8a (half-gap separation).**  In a metrizable space, compact cores `K i` disjoint from
closed sets `E i` have open neighbourhoods `T i` still disjoint from `E i`, such that `T i`
and `T j` are disjoint whenever `K j ⊆ E i` and `K i ⊆ E j`. -/
theorem exists_halfGap_open {X ι : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {K E : ι → Set X} (hK : ∀ i, IsCompact (K i)) (hE : ∀ i, IsClosed (E i))
    (hKE : ∀ i, Disjoint (K i) (E i)) :
    ∃ T : ι → Set X, (∀ i, IsOpen (T i)) ∧ (∀ i, K i ⊆ T i) ∧ (∀ i, Disjoint (T i) (E i)) ∧
      ∀ i j, K j ⊆ E i → K i ⊆ E j → Disjoint (T i) (T j) := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have : ∀ i, ∃ δ, 0 < δ ∧ thickening δ (K i) ⊆ (E i)ᶜ := fun i =>
    (hK i).exists_thickening_subset_open (hE i).isOpen_compl
      (fun x hx hxE => Set.disjoint_left.1 (hKE i) hx hxE)
  choose δ hδ hsub using this
  refine ⟨fun i => thickening (δ i / 2) (K i), fun i => isOpen_thickening,
    fun i => self_subset_thickening (by linarith [hδ i]) _, fun i => ?_, ?_⟩
  · exact Set.disjoint_left.2 fun x hx hxE =>
      hsub i (thickening_mono (by linarith [hδ i]) _ hx) hxE
  · intro i j hji hij
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxi
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxj
    rcases le_total (δ i) (δ j) with h | h
    · have : y ∈ thickening (δ j) (K j) := mem_thickening_iff.2
        ⟨z, hz, by linarith [dist_triangle y x z, dist_comm x y]⟩
      exact hsub j this (hij hy)
    · have : z ∈ thickening (δ i) (K i) := mem_thickening_iff.2
        ⟨y, hy, by linarith [dist_triangle z x y, dist_comm x z]⟩
      exact hsub i this (hji hz)

/-- Preconnectedness of the chart preimage of a convex set inside the target. -/
theorem isPreconnected_source_inter_preimage {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph X ℂ} {S : Set ℂ} (hS : Convex ℝ S) (hSt : S ⊆ e.target) :
    IsPreconnected (e.source ∩ e ⁻¹' S) := by
  rw [← e.symm_image_eq_source_inter_preimage hSt]
  exact hS.isPreconnected.image _ (e.continuousOn_symm.mono hSt)

/-- Convexity is preserved by complex-affine preimages. -/
theorem convex_affine_preimage_complex {S : Set ℂ} (hS : Convex ℝ S) (α β : ℂ) :
    Convex ℝ {w : ℂ | α * w + β ∈ S} := by
  intro x hx y hy s t hs ht hst
  show α * (s • x + t • y) + β ∈ S
  have : α * (s • x + t • y) + β = s • (α * x + β) + t • (α * y + β) := by
    have ht' : t = 1 - s := by linarith
    subst ht'
    simp only [Complex.real_smul]; push_cast; ring
  rw [this]
  exact hS hx hy hs ht hst

end Generic

/-! ## Rectangle widths -/

section Width

variable {X : Type*} [TopologicalSpace X]

/-- **Rectangle width.**  If the straight chart segment `u ↦ e.symm (a + u (b - a))`,
`u ∈ [u₁, u₂]`, lies in the chart target and in an open `U`, then so does a closed chart
rectangle `{z | re z ∈ [u₁, u₂], |im z| ≤ δ}` around it. -/
theorem exists_rect_width {e : OpenPartialHomeomorph X ℂ} {a b : ℂ} {u₁ u₂ : ℝ} {U : Set X}
    (hU : IsOpen U)
    (h : ∀ u ∈ Icc u₁ u₂, a + (u : ℂ) * (b - a) ∈ e.target ∧ e.symm (a + (u : ℂ) * (b - a)) ∈ U) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc u₁ u₂ → |z.im| ≤ δ →
      a + z * (b - a) ∈ e.target ∧ e.symm (a + z * (b - a)) ∈ U := by
  set O : Set ℂ := (fun z : ℂ => a + z * (b - a)) ⁻¹' (e.target ∩ e.symm ⁻¹' U) with hO
  have hOo : IsOpen O := (e.isOpen_inter_preimage_symm hU).preimage (by fun_prop)
  have hK : IsCompact (((↑) : ℝ → ℂ) '' Icc u₁ u₂) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hKO : ((↑) : ℝ → ℂ) '' Icc u₁ u₂ ⊆ O := by
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hOo hKO
  refine ⟨δ / 2, by linarith, fun z hz hzi => ?_⟩
  have : z ∈ thickening δ (((↑) : ℝ → ℂ) '' Icc u₁ u₂) := by
    refine mem_thickening_iff.2 ⟨(z.re : ℂ), ⟨z.re, hz, rfl⟩, ?_⟩
    rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, Real.dist_eq, sub_zero]
    linarith
  exact hsub this

end Width

/-! ## Chart coordinates along the anchored ray -/

namespace AnchoredRayData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {V : Set X} {x₀ p : X} (d : AnchoredRayData V x₀ p)

/-- The affine chart coordinate of segment `n`: `toC n z = a n + z (b n - a n)`. -/
def toC (n : ℕ) (z : ℂ) : ℂ := d.a n + z * (d.b n - d.a n)

/-- The inverse of `toC n`: `rc n w = (w - a n) / (b n - a n)`. -/
def rc (n : ℕ) (w : ℂ) : ℂ := (w - d.a n) / (d.b n - d.a n)

/-- The point of `X` with coordinate `z` in the chart of segment `n`. -/
def pt (n : ℕ) (z : ℂ) : X := (d.e n).symm (d.toC n z)

/-- The `n`-th junction point, the end of segment `n` and the start of segment `n + 1`. -/
def q (n : ℕ) : X := (d.e n).symm (d.b n)

/-- The junction coordinate at `q n`, in the chart of segment `n`; segment `n` arrives along
`[0, 1]`. -/
def zeta (n : ℕ) (x : X) : ℂ := 1 - d.rc n (d.e n x)

theorem sub_ne (n : ℕ) : d.b n - d.a n ≠ 0 := sub_ne_zero.2 (d.hab n).symm

@[simp] theorem rc_toC (n : ℕ) (z : ℂ) : d.rc n (d.toC n z) = z := by
  simp only [rc, toC, add_sub_cancel_left]
  exact mul_div_cancel_right₀ z (d.sub_ne n)

@[simp] theorem toC_rc (n : ℕ) (w : ℂ) : d.toC n (d.rc n w) = w := by
  simp only [rc, toC]
  rw [div_mul_cancel₀ _ (d.sub_ne n)]; ring

theorem toC_injective (n : ℕ) : Injective (d.toC n) := fun z w h => by
  simpa using congrArg (d.rc n) h

theorem rc_injective (n : ℕ) : Injective (d.rc n) := fun z w h => by
  simpa using congrArg (d.toC n) h

@[simp] theorem toC_one (n : ℕ) : d.toC n 1 = d.b n := by simp [toC]

@[simp] theorem toC_zero (n : ℕ) : d.toC n 0 = d.a n := by simp [toC]

theorem continuous_toC (n : ℕ) : Continuous (d.toC n) := by unfold toC; fun_prop

theorem continuous_rc (n : ℕ) : Continuous (d.rc n) := by unfold rc; fun_prop

theorem toC_ofReal (n : ℕ) (u : ℝ) : d.toC n u = d.a n + u • (d.b n - d.a n) := by
  simp [toC, Complex.real_smul]

theorem toC_mem_segment (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    d.toC n u ∈ segment ℝ (d.a n) (d.b n) := by
  rw [segment_eq_image', d.toC_ofReal]; exact ⟨u, hu, rfl⟩

theorem toC_mem_target (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    d.toC n u ∈ (d.e n).target :=
  d.htgt n (d.toC_mem_segment n hu)

theorem pt_mem_source (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : d.pt n u ∈ (d.e n).source :=
  (d.e n).map_target (d.toC_mem_target n hu)

theorem e_pt (n : ℕ) {z : ℂ} (hz : d.toC n z ∈ (d.e n).target) :
    d.e n (d.pt n z) = d.toC n z :=
  (d.e n).right_inv hz

theorem pt_e (n : ℕ) {x : X} (hx : x ∈ (d.e n).source) : d.pt n (d.rc n (d.e n x)) = x := by
  simp only [pt, toC_rc]; exact (d.e n).left_inv hx

theorem zeta_pt (n : ℕ) {z : ℂ} (hz : d.toC n z ∈ (d.e n).target) :
    d.zeta n (d.pt n z) = 1 - z := by
  simp only [zeta, d.e_pt n hz, rc_toC]

theorem pt_mem_seg (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : d.pt n u ∈ d.seg n :=
  ⟨_, d.toC_mem_segment n hu, rfl⟩

theorem mem_seg_iff {n : ℕ} {x : X} : x ∈ d.seg n ↔ ∃ u ∈ Icc (0 : ℝ) 1, x = d.pt n u := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [segment_eq_image'] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, hu, by rw [pt, d.toC_ofReal]⟩
  · rintro ⟨u, hu, rfl⟩
    exact d.pt_mem_seg n hu

theorem pt_injOn (n : ℕ) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : d.pt n u = d.pt n v) : u = v := by
  have := congrArg (d.e n) h
  rw [d.e_pt n (d.toC_mem_target n hu), d.e_pt n (d.toC_mem_target n hv)] at this
  exact_mod_cast d.toC_injective n this

theorem seg_subset_ray (n : ℕ) : d.seg n ⊆ d.ray := subset_iUnion d.seg n

theorem q_eq_pt_one (n : ℕ) : d.q n = d.pt n 1 := by simp [q, pt]

theorem q_eq_pt_zero (n : ℕ) : d.q n = d.pt (n + 1) 0 := by
  simp only [q, pt, toC_zero]; exact d.hchain n

theorem q_mem_seg (n : ℕ) : d.q n ∈ d.seg n := by
  rw [d.q_eq_pt_one]; exact d.pt_mem_seg n ⟨zero_le_one, le_rfl⟩

theorem q_mem_seg_succ (n : ℕ) : d.q n ∈ d.seg (n + 1) := by
  rw [d.q_eq_pt_zero]; exact d.pt_mem_seg (n + 1) ⟨le_rfl, zero_le_one⟩

theorem seg_inter_succ (n : ℕ) : d.seg n ∩ d.seg (n + 1) ⊆ {d.q n} := d.hadj n

/-- Segments whose indices differ by at least two are disjoint (both orders). -/
theorem disjoint_seg_of_far {m n : ℕ} (h : m + 2 ≤ n ∨ n + 2 ≤ m) :
    Disjoint (d.seg m) (d.seg n) := by
  rcases h with h | h
  · exact d.hfar m n h
  · exact (d.hfar n m h).symm

/-- A point of segment `n` with a parameter `u < 1` is not on segment `n + 1`. -/
theorem pt_not_mem_seg_succ (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu1 : u < 1) :
    d.pt n u ∉ d.seg (n + 1) := by
  intro h
  have hq : d.pt n u = d.q n := d.seg_inter_succ n ⟨d.pt_mem_seg n hu, h⟩
  rw [d.q_eq_pt_one] at hq
  have := d.pt_injOn n hu ⟨zero_le_one, le_rfl⟩ (by exact_mod_cast hq)
  linarith

/-- A point of segment `n + 1` with a parameter `t > 0` is not on segment `n`. -/
theorem pt_succ_not_mem_seg (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < t) :
    d.pt (n + 1) t ∉ d.seg n := by
  intro h
  have hq : d.pt (n + 1) t = d.q n := d.seg_inter_succ n ⟨h, d.pt_mem_seg (n + 1) ht⟩
  rw [d.q_eq_pt_zero] at hq
  have := d.pt_injOn (n + 1) ht ⟨le_rfl, zero_le_one⟩ (by exact_mod_cast hq)
  linarith

/-- The union of the segments with indices in a set `S` is closed. -/
theorem isClosed_iUnion_seg_of [T2Space X] (S : Set ℕ) : IsClosed (⋃ m ∈ S, d.seg m) := by
  refine (d.locallyFinite_seg.subset fun n => iUnion_subset fun _ => subset_rfl).isClosed_iUnion
    fun n => ?_
  by_cases h : n ∈ S
  · simpa [h] using (d.isCompact_seg n).isClosed
  · simp [h]

/-- The image of a parameter interval of segment `n` is compact. -/
theorem isCompact_pt_image (n : ℕ) {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h1 : u₂ ≤ 1) :
    IsCompact ((fun u : ℝ => d.pt n u) '' Icc u₁ u₂) := by
  refine isCompact_Icc.image_of_continuousOn ?_
  refine (d.e n).continuousOn_symm.comp (d.continuous_toC n |>.comp
    Complex.continuous_ofReal).continuousOn fun u hu => ?_
  exact d.toC_mem_target n ⟨h0.trans hu.1, hu.2.trans h1⟩

/-! ## Junction disks -/

/-- The slit disk `ball 0 ρ \ [0, ∞)` of `polar_side`. -/
def slitDisk (ρ : ℝ) : Set ℂ := ball (0 : ℂ) ρ \ ((↑) : ℝ → ℂ) '' Ici 0

/-- The junction disk of radius `ρ` at `q n`, in the junction coordinate `zeta n`. -/
def J (n : ℕ) (ρ : ℝ) : Set X := (d.e n).source ∩ {x | ‖d.zeta n x‖ < ρ}

theorem continuousOn_zeta (n : ℕ) : ContinuousOn (d.zeta n) (d.e n).source := by
  unfold zeta
  exact continuousOn_const.sub ((d.continuous_rc n).comp_continuousOn (d.e n).continuousOn)

theorem isOpen_J (n : ℕ) (ρ : ℝ) : IsOpen (d.J n ρ) :=
  (d.continuousOn_zeta n).isOpen_inter_preimage (d.e n).open_source
    (isOpen_lt continuous_norm continuous_const)

/-- Points of segment `n` close to its end lie in the junction disk. -/
theorem pt_mem_J (n : ℕ) {ρ : ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hρ : 1 - u < ρ) :
    d.pt n u ∈ d.J n ρ := by
  refine ⟨d.pt_mem_source n hu, ?_⟩
  show ‖d.zeta n (d.pt n u)‖ < ρ
  rw [d.zeta_pt n (d.toC_mem_target n hu)]
  rw [show (1 : ℂ) - u = ((1 - u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.2])]
  exact hρ

/-- **Junction data at `q n`** (design §4).  A radius `ρ < 1/2`, a time `t₁ ≤ 1/2` and the
polar side function `σJ` of `polar_side`, read through the junction coordinate `zeta n`. -/
structure Junction (n : ℕ) where
  /-- The radius of the junction disk, in the coordinate `zeta n`. -/
  ρ : ℝ
  /-- Segment `n + 1` stays in the junction disk up to this time. -/
  t₁ : ℝ
  /-- The polar side function. -/
  σJ : ℂ → ℝ
  hρ : 0 < ρ
  hρ2 : ρ < 1 / 2
  ht₁ : 0 < t₁
  ht₁2 : t₁ ≤ 1 / 2
  htgt : ∀ z : ℂ, ‖1 - z‖ < ρ → d.toC n z ∈ (d.e n).target
  hR : ∀ x ∈ d.J n ρ, x ∉ d.ray ↔ (d.zeta n x ∈ slitDisk ρ ∧ σJ (d.zeta n x) ≠ 0)
  hcont : ContinuousOn σJ (slitDisk ρ)
  hslit : ∀ s ∈ Ioo 0 ρ, ∀ U ∈ 𝓝 (s : ℂ),
    (∃ ζ ∈ U ∩ slitDisk ρ, σJ ζ < 0) ∧ (∃ ζ ∈ U ∩ slitDisk ρ, 0 < σJ ζ)
  hmemJ : ∀ t ∈ Ico 0 t₁, d.pt (n + 1) t ∈ d.J n ρ
  harc : ∀ t ∈ Ioo 0 t₁, ∀ U ∈ 𝓝 (d.zeta n (d.pt (n + 1) t)),
    (∃ ζ ∈ U ∩ slitDisk ρ, σJ ζ < 0) ∧ (∃ ζ ∈ U ∩ slitDisk ρ, 0 < σJ ζ)

/-- **Existence of junction data** inside any open neighbourhood `G` of `q n` missing the
segments other than `n` and `n + 1`. -/
theorem exists_junction [T2Space X] (n : ℕ) {G : Set X} (hGo : IsOpen G) (hqG : d.q n ∈ G)
    (hGseg : ∀ m, m ≠ n → m ≠ n + 1 → Disjoint G (d.seg m)) :
    ∃ j : d.Junction n, d.J n j.ρ ⊆ G := by
  set A := d.e n with hA
  set B := d.e (n + 1) with hB
  have hqA : d.q n ∈ A.source := by
    rw [d.q_eq_pt_one]; exact_mod_cast d.pt_mem_source n ⟨zero_le_one, le_rfl⟩
  have hqB : d.q n ∈ B.source := by
    rw [d.q_eq_pt_zero]; exact_mod_cast d.pt_mem_source (n + 1) ⟨le_rfl, zero_le_one⟩
  have hbt : d.b n ∈ A.target := by
    have := d.toC_mem_target n (u := 1) ⟨zero_le_one, le_rfl⟩
    simpa using this
  have hAq : A (d.q n) = d.b n := A.right_inv hbt
  have hBq : B (d.q n) = d.a (n + 1) := by
    rw [d.q_eq_pt_zero]
    have := d.e_pt (n + 1) (z := ((0 : ℝ) : ℂ)) (d.toC_mem_target (n + 1) ⟨le_rfl, zero_le_one⟩)
    simpa using this
  obtain ⟨t₀, ht₀, hsrc, hcont, hmono⟩ := transition_radial_strictMonoOn (d.he (n + 1))
    (d.he n) (x := d.q n) ⟨hqB, hqA⟩ (v := d.b (n + 1) - d.a (n + 1)) (d.sub_ne (n + 1))
  have hBt : ∀ t : ℝ, B (d.q n) + t • (d.b (n + 1) - d.a (n + 1)) = d.toC (n + 1) t := by
    intro t; rw [hBq, d.toC_ofReal]
  simp only [← hA, ← hB] at hsrc hcont hmono
  simp only [hBt] at hsrc hcont hmono
  set t₂ := min t₀ (1 / 2) with ht₂
  have ht₂0 : 0 < t₂ := lt_min ht₀ (by norm_num)
  have ht₂t₀ : t₂ ≤ t₀ := min_le_left _ _
  have ht₂h : t₂ ≤ 1 / 2 := min_le_right _ _
  have hI2 : Icc 0 t₂ ⊆ Icc 0 t₀ := Icc_subset_Icc_right ht₂t₀
  have hI1 : ∀ {t : ℝ}, t ∈ Icc 0 t₂ → t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨ht.1, ht.2.trans (ht₂h.trans (by norm_num))⟩
  -- the curve
  set c : ℝ → ℂ := fun t => d.zeta n (d.pt (n + 1) t) with hcdef
  have hptA : ∀ t ∈ Icc 0 t₂, d.pt (n + 1) t ∈ A.source := fun t ht => (hsrc t (hI2 ht)).2
  have hc_eq : ∀ t, c t = 1 - d.rc n (A (B.symm (d.toC (n + 1) t))) := fun t => rfl
  have hcc : ContinuousOn c (Icc 0 t₂) := by
    have : ContinuousOn (fun t : ℝ => A (B.symm (d.toC (n + 1) t))) (Icc 0 t₂) :=
      hcont.mono hI2
    exact continuousOn_const.sub ((d.continuous_rc n).comp_continuousOn this)
  have hnorm : ∀ t, ‖c t‖ = ‖A (B.symm (d.toC (n + 1) t)) - A (d.q n)‖ / ‖d.b n - d.a n‖ := by
    intro t
    have : c t = -((A (B.symm (d.toC (n + 1) t)) - d.b n) / (d.b n - d.a n)) := by
      rw [hc_eq]; simp only [rc]; field_simp [d.sub_ne n]; ring
    rw [this, norm_neg, norm_div, hAq]
  have hcmono : StrictMonoOn (fun t => ‖c t‖) (Icc 0 t₂) := by
    intro s hs t ht hst
    simp only [hnorm]
    exact div_lt_div_of_pos_right ((hmono.mono hI2) hs ht hst) (norm_pos_iff.2 (d.sub_ne n))
  have hc0 : c 0 = 0 := by
    rw [hc_eq]
    have : B.symm (d.toC (n + 1) ((0 : ℝ) : ℂ)) = d.q n := by
      rw [d.q_eq_pt_zero]; rfl
    rw [this, hAq]
    simp [rc, d.sub_ne n]
  have h0mem : (0 : ℝ) ∈ Icc 0 t₂ := ⟨le_rfl, ht₂0.le⟩
  have ht₂mem : t₂ ∈ Icc 0 t₂ := ⟨ht₂0.le, le_rfl⟩
  have hct₂ : 0 < ‖c t₂‖ := by
    have := hcmono h0mem ht₂mem ht₂0
    simpa [hc0] using this
  -- the tail of segment `n + 1`
  set Tl : Set X := (fun u : ℝ => d.pt (n + 1) u) '' Icc t₂ 1 with hTl
  have hTlc : IsClosed Tl := (d.isCompact_pt_image (n + 1) ht₂0.le le_rfl).isClosed
  have hqTl : d.q n ∉ Tl := by
    rintro ⟨u, hu, hqu⟩
    rw [d.q_eq_pt_zero] at hqu
    have := d.pt_injOn (n + 1) ⟨ht₂0.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩
      (by exact_mod_cast hqu)
    linarith [hu.1]
  set G' : Set X := G ∩ Tlᶜ with hG'
  have hG'o : IsOpen G' := hGo.inter hTlc.isOpen_compl
  -- a ball in the junction coordinate mapping into `G'`
  set O : Set ℂ := d.toC n ⁻¹' (A.target ∩ A.symm ⁻¹' G') with hO
  have hOo : IsOpen O := (A.isOpen_inter_preimage_symm hG'o).preimage (d.continuous_toC n)
  have h1O : (1 : ℂ) ∈ O := by
    refine ⟨?_, ?_⟩
    · simpa using d.toC_mem_target n (u := 1) ⟨zero_le_one, le_rfl⟩
    · show A.symm (d.toC n 1) ∈ G'
      rw [toC_one]; exact ⟨hqG, hqTl⟩
  obtain ⟨ε₁, hε₁, hε₁O⟩ := Metric.isOpen_iff.1 hOo 1 h1O
  set ρ : ℝ := min (min ε₁ (1 / 4)) ‖c t₂‖ with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min hε₁ (by norm_num)) hct₂
  have hρε : ρ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρc : ρ ≤ ‖c t₂‖ := min_le_right _ _
  obtain ⟨t₁, ht₁, hct₁⟩ := exists_norm_eq_of_continuousOn ht₂0.le hcc hc0 hρ0 hρc
  have hI12 : Icc 0 t₁ ⊆ Icc 0 t₂ := Icc_subset_Icc_right ht₁.2
  have ht₁mem : t₁ ∈ Icc 0 t₂ := ⟨ht₁.1.le, ht₁.2⟩
  -- `‖c t‖ < ρ` forces `t < t₁`
  have hlt : ∀ t ∈ Icc 0 t₂, ‖c t‖ < ρ → t < t₁ := by
    intro t ht hct
    by_contra hge
    push Not at hge
    have := hcmono.monotoneOn ht₁mem ht hge
    linarith
  -- the ball maps into `G'`
  have hball : ∀ z : ℂ, ‖1 - z‖ < ρ → d.toC n z ∈ A.target ∧ A.symm (d.toC n z) ∈ G' := by
    intro z hz
    have : z ∈ ball (1 : ℂ) ε₁ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith
    exact hε₁O this
  have hJG' : d.J n ρ ⊆ G' := by
    rintro x ⟨hxs, hxρ⟩
    have := (hball (d.rc n (A x)) (by simpa [zeta] using hxρ)).2
    rwa [toC_rc, A.left_inv hxs] at this
  -- `hoff`
  have hoff : ∀ t ∈ Ioo 0 t₁, c t ∉ ((↑) : ℝ → ℂ) '' Ici 0 := by
    rintro t ht ⟨s, hs, hcs⟩
    have ht2 : t ∈ Icc 0 t₂ := hI12 (Ioo_subset_Icc_self ht)
    have hnc : ‖c t‖ < ρ := by
      have := hcmono ht2 ht₁mem ht.2
      simpa [hct₁] using this
    have hs' : s < ρ := by
      rw [← hcs, Complex.norm_real, Real.norm_of_nonneg hs] at hnc; exact hnc
    have hy := hptA t ht2
    -- the point lies on segment `n`
    have hAy : A (d.pt (n + 1) t) = d.toC n ((1 - s : ℝ) : ℂ) := by
      have h1 : d.rc n (A (d.pt (n + 1) t)) = ((1 - s : ℝ) : ℂ) := by
        have : c t = s := hcs.symm
        simp only [hcdef, zeta] at this
        push_cast
        linear_combination -this
      rw [← h1, toC_rc]
    have hy_seg : d.pt (n + 1) t ∈ d.seg n := by
      have : d.pt (n + 1) t = d.pt n ((1 - s : ℝ) : ℂ) := by
        rw [← A.left_inv hy, hAy]; rfl
      rw [this]
      have hs0 : (0 : ℝ) ≤ s := hs
      exact d.pt_mem_seg n ⟨by linarith, by linarith⟩
    exact d.pt_succ_not_mem_seg n (hI1 ht2) ht.1 hy_seg
  obtain ⟨σJ, hσc, hzero, harcD, hslit, harc⟩ := polar_side hρ0 ht₁.1 (hcc.mono hI12) hc0
    (hcmono.mono hI12) hct₁ hoff
  refine ⟨⟨ρ, t₁, σJ, hρ0, by linarith, ht₁.1, ht₁.2.trans ht₂h, fun z hz => (hball z hz).1,
    ?_, hσc, hslit, ?_, harc⟩, fun x hx => (hJG' hx).1⟩
  · -- the ray inside the junction disk
    intro x hx
    obtain ⟨hxs, hxρ⟩ := hx
    have hxρ' : ‖d.zeta n x‖ < ρ := hxρ
    have hxG' := hJG' ⟨hxs, hxρ⟩
    constructor
    · intro hxR
      have hball' : d.zeta n x ∈ ball (0 : ℂ) ρ := by rwa [mem_ball, dist_zero_right]
      have hslitx : d.zeta n x ∈ slitDisk ρ := by
        refine ⟨hball', ?_⟩
        rintro ⟨s, hs, hzs⟩
        have hs' : s < ρ := by
          rw [← hzs, Complex.norm_real, Real.norm_of_nonneg hs] at hxρ'; exact hxρ'
        have h1 : d.rc n (A x) = ((1 - s : ℝ) : ℂ) := by
          simp only [zeta] at hzs; push_cast; linear_combination hzs
        have : x = d.pt n ((1 - s : ℝ) : ℂ) := by
          rw [← h1, d.pt_e n hxs]
        have hs0 : (0 : ℝ) ≤ s := hs
        exact hxR (d.seg_subset_ray n (this ▸ d.pt_mem_seg n ⟨by linarith, by linarith⟩))
      refine ⟨hslitx, fun h0 => ?_⟩
      obtain ⟨t, ht, hct⟩ := (hzero _ hslitx).1 h0
      have ht2 : t ∈ Icc 0 t₂ := hI12 (Ioo_subset_Icc_self ht)
      have : A x = A (d.pt (n + 1) t) := by
        have h := hct
        simp only [hcdef, zeta, sub_right_inj] at h
        exact (d.rc_injective n h).symm
      have hxe : x = d.pt (n + 1) t := A.injOn hxs (hptA t ht2) this
      exact hxR (d.seg_subset_ray (n + 1) (hxe ▸ d.pt_mem_seg (n + 1) (hI1 ht2)))
    · rintro ⟨hslitx, hσ⟩ hxR
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxR
      by_cases hmn : m = n
      · subst hmn
        obtain ⟨u, hu, rfl⟩ := d.mem_seg_iff.1 hm
        rw [d.zeta_pt m (d.toC_mem_target m hu)] at hslitx
        exact hslitx.2 ⟨1 - u, by simp only [mem_Ici]; linarith [hu.2], by push_cast; ring⟩
      by_cases hmn1 : m = n + 1
      · subst hmn1
        obtain ⟨t, ht, rfl⟩ := d.mem_seg_iff.1 hm
        by_cases htt : t₂ ≤ t
        · exact hxG'.2 ⟨t, ⟨htt, ht.2⟩, rfl⟩
        · push Not at htt
          have ht2 : t ∈ Icc 0 t₂ := ⟨ht.1, htt.le⟩
          have htt₁ : t < t₁ := hlt t ht2 hxρ'
          rcases ht.1.lt_or_eq with ht0 | ht0
          · exact hσ ((hzero _ hslitx).2 ⟨t, ⟨ht0, htt₁⟩, rfl⟩)
          · subst ht0
            exact hslitx.2 ⟨0, le_rfl, by show ((0 : ℝ) : ℂ) = c 0; rw [hc0]; simp⟩
      · exact Set.disjoint_left.1 (hGseg m hmn hmn1) hxG'.1 hm
  · -- segment `n + 1` up to `t₁` lies in the junction disk
    intro t ht
    have ht2 : t ∈ Icc 0 t₂ := hI12 (Ico_subset_Icc_self ht)
    refine ⟨hptA t ht2, ?_⟩
    show ‖c t‖ < ρ
    have := hcmono ht2 ht₁mem ht.2
    simpa [hct₁] using this

end AnchoredRayData

end Uniformization

end

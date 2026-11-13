/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.TubeChain

@[expose] public section

/-!
# The chain of tube pieces along the anchored ray (design lemmas L7, L8)

Given an `AnchoredRayData d` (`Fill/AnchoredRay.lean`), this file builds an open side
partition of a neighbourhood of the ray:

* `exists_side_partition` — an open `W ⊆ Z` containing `ray \ {p}` and, for each choice of
  the initial sign `s₀ = ±1`, open disjoint `A, B` with `A ∪ B = W \ ray`; near `p`, in the
  half-disk chart `ψ`, `A` is the half `{s₀ (y₀ - im) > 0}` of the left half-disk and `B` the
  other half.

## Construction

The chain of pieces is `interleave Rect J'`:

* `Rect n` — an open chart rectangle around the middle part of segment `n`
  (`rc n ∈ (us n, ue n) × (-δ n, δ n)`), with `us 0 = 0`, `us (n + 1) = t₁ n / 3` and
  `ue n = 1 - ρ n / 2`;
* `J' n` — the junction disk `J n (ρ n)` at `q n` minus the compact rectangle `CR n` of segment
  `n + 1` over `[2 t₁ n / 3, ue (n + 1)]` (the design's "J′ trick"), so that `J' n` meets
  `Rect (n + 1)` only in the box over `(t₁ n / 3, 2 t₁ n / 3)`, which lies in `J n`.

Raw side functions: `im (rc n (e n x))` on `Rect n`, `σJ n (zeta n x)` on `J' n`.

**Separation (L8).**  Simpler than the design: two applications of the half-gap lemma
`exists_halfGap_open`, no per-piece metric bookkeeping.

* Segment shells `H n ⊇ seg n` with `H n ∩ H m = ∅` for `|n - m| ≥ 2`.  Rectangles lie in
  `H n`, junction disks in `H n ∩ H (n + 1)`.  This separates every far pair of pieces except
  consecutive rectangles.
* Stem shells `T n ⊇ stem n` (the parameter interval `[us n, ue n]` of segment `n`), pairwise
  disjoint and each missing every other segment.  Rectangles lie in `T n`.  This separates
  consecutive rectangles and gives `Rect n ∩ ray ⊆ seg n`.

Junction radii are chosen (`exists_junction`) inside `H n ∩ H (n + 1) ∩ Z`, off the clean disk
at `p` and off all segments other than `n`, `n + 1`.  Widths come from `exists_rect_width`.
Nothing is recursive except the flips (`exists_chain_flips`).

**Overlaps (L7).**  `Rect n ∩ J' n` is handled in chart `e n`: the two halves of
`Rect n ∩ J n` are convex.  `J' n ∩ Rect (n + 1)` is handled in chart `e (n + 1)`: it lies in
the box, whose halves are convex.  In both cases `polar_side`'s "both signs" clauses (at the
slit point `3ρ/4`, resp. the arc point `t₁ / 2`) feed `sign_dichotomy`.
-/

open Set Metric Topology Filter Function

noncomputable section

namespace Uniformization

open Rado

@[simp] theorem interleave_zero {α : Type*} (f g : ℕ → α) : interleave f g 0 = f 0 := by
  simp [interleave]

namespace AnchoredRayData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {V : Set X} {x₀ p : X} (d : AnchoredRayData V x₀ p)

/-! ## The clean disk and the first segment -/

/-- The clean disk at `p`, met by no segment `n ≥ 1`. -/
def clean : Set X := d.ψ.symm '' closedBall (d.ψ p) d.ρ

theorem closedBall_ρ_subset_target : closedBall (d.ψ p) d.ρ ⊆ d.ψ.target :=
  (closedBall_subset_ball (by linarith [d.hρσ, d.hσr, d.hσ])).trans d.hbtgt

theorem isClosed_clean [T2Space X] : IsClosed d.clean :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (d.ψ.continuousOn_symm.mono d.closedBall_ρ_subset_target)).isClosed

theorem disjoint_clean_seg {n : ℕ} (hn : 0 < n) : Disjoint d.clean (d.seg n) := d.hclean n hn

theorem toC_zero_eq (z : ℂ) : d.toC 0 z = d.ψ p - z * d.σ := by
  simp only [toC, d.ha0, d.hb0]; ring

theorem rc_zero_eq (w : ℂ) : d.rc 0 w = (d.ψ p - w) / d.σ := by
  have hσ : (d.σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 d.hσ.ne'
  simp only [rc, d.ha0, d.hb0]
  rw [show d.ψ p - (d.σ : ℂ) - d.ψ p = -(d.σ : ℂ) by ring]
  field_simp
  ring

theorem rc_zero_re (w : ℂ) : (d.rc 0 w).re = (d.c - w.re) / d.σ := by
  rw [rc_zero_eq, ← d.hψre]
  simp [Complex.div_ofReal_re]

theorem rc_zero_im (w : ℂ) : (d.rc 0 w).im = ((d.ψ p).im - w.im) / d.σ := by
  rw [rc_zero_eq]
  simp [Complex.div_ofReal_im]

theorem pt_zero_zero : d.pt 0 0 = p := by
  simp only [pt, toC_zero]; rw [d.he0, d.ha0]; exact d.ψ.left_inv d.hpψ

/-! ## Rectangles -/

/-- The open chart rectangle `rc n ∈ (u₁, u₂) × (-δ, δ)` of segment `n`. -/
def rect (n : ℕ) (u₁ u₂ δ : ℝ) : Set X :=
  (d.e n).source ∩ {x | (d.rc n (d.e n x)).re ∈ Ioo u₁ u₂ ∧ |(d.rc n (d.e n x)).im| < δ}

/-- The closed chart rectangle `rc n ∈ [u₁, u₂] × [-δ, δ]`, as an image. -/
def crect (n : ℕ) (u₁ u₂ δ : ℝ) : Set X :=
  (fun z => d.pt n z) '' {z : ℂ | z.re ∈ Icc u₁ u₂ ∧ |z.im| ≤ δ}

theorem isOpen_rect (n : ℕ) (u₁ u₂ δ : ℝ) : IsOpen (d.rect n u₁ u₂ δ) := by
  refine (d.e n).isOpen_inter_preimage (s := {w | (d.rc n w).re ∈ Ioo u₁ u₂ ∧
    |(d.rc n w).im| < δ}) ?_
  have hc := d.continuous_rc n
  exact ((isOpen_Ioo.preimage (Complex.continuous_re.comp hc)).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hc)) continuous_const))

theorem isCompact_crect [T2Space X] (n : ℕ) {u₁ u₂ δ : ℝ}
    (h : ∀ z : ℂ, z.re ∈ Icc u₁ u₂ → |z.im| ≤ δ → d.toC n z ∈ (d.e n).target) :
    IsCompact (d.crect n u₁ u₂ δ) := by
  have hK : IsCompact {z : ℂ | z.re ∈ Icc u₁ u₂ ∧ |z.im| ≤ δ} := by
    have : {z : ℂ | z.re ∈ Icc u₁ u₂ ∧ |z.im| ≤ δ} = Icc u₁ u₂ ×ℂ Icc (-δ) δ := by
      ext z; simp [Complex.mem_reProdIm, abs_le]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  exact hK.image_of_continuousOn ((d.e n).continuousOn_symm.comp
    (d.continuous_toC n).continuousOn fun z hz => h z hz.1 hz.2)

/-- Points of a rectangle are images of their coordinates. -/
theorem mem_rect_iff {n : ℕ} {u₁ u₂ δ : ℝ} {x : X} :
    x ∈ d.rect n u₁ u₂ δ ↔ x ∈ (d.e n).source ∧ (d.rc n (d.e n x)).re ∈ Ioo u₁ u₂ ∧
      |(d.rc n (d.e n x)).im| < δ := Iff.rfl

theorem rect_subset {n : ℕ} {u₁ u₂ δ : ℝ} {U : Set X}
    (h : ∀ z : ℂ, z.re ∈ Icc u₁ u₂ → |z.im| ≤ δ → d.pt n z ∈ U) : d.rect n u₁ u₂ δ ⊆ U := by
  rintro x ⟨hxs, hre, him⟩
  have := h _ (Ioo_subset_Icc_self hre) him.le
  rwa [d.pt_e n hxs] at this

theorem crect_subset {n : ℕ} {u₁ u₂ δ : ℝ} {U : Set X}
    (h : ∀ z : ℂ, z.re ∈ Icc u₁ u₂ → |z.im| ≤ δ → d.pt n z ∈ U) : d.crect n u₁ u₂ δ ⊆ U := by
  rintro _ ⟨z, hz, rfl⟩; exact h z hz.1 hz.2

/-- A real parameter in `(u₁, u₂)` gives a point of the rectangle. -/
theorem pt_mem_rect {n : ℕ} {u₁ u₂ δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u ∈ Ioo u₁ u₂) : d.pt n u ∈ d.rect n u₁ u₂ δ := by
  refine ⟨d.pt_mem_source n hu, ?_, ?_⟩ <;> rw [d.e_pt n (d.toC_mem_target n hu), rc_toC]
  · simpa using hu'
  · simpa using hδ

/-- Convexity of a set described in the chart coordinate `rc n`. -/
theorem convex_rc_preimage (n : ℕ) {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ {w : ℂ | d.rc n w ∈ S} := by
  have : {w : ℂ | d.rc n w ∈ S} =
      {w : ℂ | (d.b n - d.a n)⁻¹ * w + (-(d.a n) * (d.b n - d.a n)⁻¹) ∈ S} := by
    ext w
    simp only [mem_ofPred_eq, rc]
    rw [show (w - d.a n) / (d.b n - d.a n) =
      (d.b n - d.a n)⁻¹ * w + (-(d.a n) * (d.b n - d.a n)⁻¹) by ring]
  rw [this]
  exact convex_affine_preimage_complex hS _ _

/-- The chart preimage of a set described in `rc n`, contained in a rectangle with target
control, is the `pt n`-image of that set. -/
theorem isPreconnected_rc_preimage (n : ℕ) {S : Set ℂ} (hS : Convex ℝ S)
    (hSt : ∀ z ∈ S, d.toC n z ∈ (d.e n).target) :
    IsPreconnected ((d.e n).source ∩ {x | d.rc n (d.e n x) ∈ S}) := by
  have hsub : {w : ℂ | d.rc n w ∈ S} ⊆ (d.e n).target := fun w hw => by
    have := hSt _ hw; rwa [toC_rc] at this
  exact isPreconnected_source_inter_preimage (d.convex_rc_preimage n hS) hsub

/-- Realising points near a junction coordinate value as points of an open set. -/
theorem exists_mem_of_zeta_nhds (n : ℕ) {Y : Set X} (hY : IsOpen Y) {y : X} (hyY : y ∈ Y)
    (hys : y ∈ (d.e n).source) {Pr : ℂ → Prop}
    (h : ∀ U ∈ 𝓝 (d.zeta n y), ∃ ζ ∈ U, Pr ζ) : ∃ x ∈ Y, Pr (d.zeta n x) := by
  set U : Set ℂ := (fun ζ => d.toC n (1 - ζ)) ⁻¹' ((d.e n).target ∩ (d.e n).symm ⁻¹' Y)
  have hUo : IsOpen U :=
    ((d.e n).isOpen_inter_preimage_symm hY).preimage
      ((d.continuous_toC n).comp (continuous_const.sub continuous_id))
  have hyU : d.zeta n y ∈ U := by
    show d.toC n (1 - (1 - d.rc n (d.e n y))) ∈ (d.e n).target ∩ (d.e n).symm ⁻¹' Y
    rw [sub_sub_cancel, toC_rc]
    exact ⟨(d.e n).map_source hys, by simpa [(d.e n).left_inv hys] using hyY⟩
  obtain ⟨ζ, hζU, hζ⟩ := h U (hUo.mem_nhds hyU)
  refine ⟨d.pt n (1 - ζ), hζU.2, ?_⟩
  rwa [d.zeta_pt n hζU.1, sub_sub_cancel]

/-! ## Junction families (shells and junction disks) -/

/-- Shells around the segments, separating far segments, together with junction data at every
junction point, the junction disks lying in the shells, in the end, and off the clean disk. -/
structure JunctionFamily where
  /-- Shell around segment `n`. -/
  H : ℕ → Set X
  hHo : ∀ n, IsOpen (H n)
  hsegH : ∀ n, d.seg n ⊆ H n
  hHfar : ∀ n m, n + 2 ≤ m → Disjoint (H n) (H m)
  /-- Junction data at `q n`. -/
  jn : ∀ n, d.Junction n
  hJH : ∀ n, d.J n (jn n).ρ ⊆ H n ∩ H (n + 1)
  hJZ : ∀ n, d.J n (jn n).ρ ⊆ connectedComponentIn (closure V)ᶜ x₀
  hJC : ∀ n, Disjoint (d.J n (jn n).ρ) d.clean

theorem q_not_mem_seg (n m : ℕ) (hmn : m ≠ n) (hmn1 : m ≠ n + 1) : d.q n ∉ d.seg m := by
  intro h
  rcases Nat.lt_or_ge m n with hlt | hge
  · exact Set.disjoint_left.1 (d.disjoint_seg_of_far (Or.inl (by omega))) h
      (d.q_mem_seg_succ n)
  · exact Set.disjoint_left.1 (d.disjoint_seg_of_far (Or.inr (by omega))) h (d.q_mem_seg n)

theorem q_mem_end (n : ℕ) : d.q n ∈ connectedComponentIn (closure V)ᶜ x₀ :=
  d.hZ (n + 1) (Nat.succ_pos n) (d.q_mem_seg_succ n)

theorem q_not_mem_clean (n : ℕ) : d.q n ∉ d.clean := fun h =>
  Set.disjoint_left.1 (d.disjoint_clean_seg (Nat.succ_pos n)) h (d.q_mem_seg_succ n)

theorem nonempty_junctionFamily [T2Space X] [TopologicalSpace.MetrizableSpace X]
    (hZo : IsOpen (connectedComponentIn (closure V)ᶜ x₀)) : Nonempty d.JunctionFamily := by
  -- segment shells
  obtain ⟨H, hHo, hsegH, -, hHdisj⟩ := exists_halfGap_open (K := d.seg)
    (E := fun n => ⋃ m ∈ {m | n + 2 ≤ m ∨ m + 2 ≤ n}, d.seg m) d.isCompact_seg
    (fun n => d.isClosed_iUnion_seg_of _)
    (fun n => Set.disjoint_iUnion₂_right.2 fun m hm => d.disjoint_seg_of_far
      (by rcases hm with h | h; exacts [Or.inl h, Or.inr h]))
  have hHfar : ∀ n m, n + 2 ≤ m → Disjoint (H n) (H m) := fun n m h =>
    hHdisj n m (subset_biUnion_of_mem (u := d.seg) (Or.inl h))
      (subset_biUnion_of_mem (u := d.seg) (Or.inr h))
  -- junction neighbourhoods
  set G : ℕ → Set X := fun n => H n ∩ H (n + 1) ∩ connectedComponentIn (closure V)ᶜ x₀ ∩
    d.cleanᶜ ∩ (⋃ m ∈ {m | m ≠ n ∧ m ≠ n + 1}, d.seg m)ᶜ with hG
  have hGo : ∀ n, IsOpen (G n) := fun n =>
    ((((hHo n).inter (hHo (n + 1))).inter hZo).inter d.isClosed_clean.isOpen_compl).inter
      (d.isClosed_iUnion_seg_of _).isOpen_compl
  have hqG : ∀ n, d.q n ∈ G n := fun n => by
    refine ⟨⟨⟨⟨hsegH n (d.q_mem_seg n), hsegH (n + 1) (d.q_mem_seg_succ n)⟩, d.q_mem_end n⟩,
      d.q_not_mem_clean n⟩, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro m ⟨hmn, hmn1⟩ hm
    exact d.q_not_mem_seg n m hmn hmn1 hm
  have hGseg : ∀ n, ∀ m, m ≠ n → m ≠ n + 1 → Disjoint (G n) (d.seg m) := fun n m hmn hmn1 =>
    Set.disjoint_left.2 fun x hx hxm => hx.2 (mem_biUnion (x := m) ⟨hmn, hmn1⟩ hxm)
  choose jn hjn using fun n => d.exists_junction n (hGo n) (hqG n) (hGseg n)
  exact ⟨{ H := H, hHo := hHo, hsegH := hsegH, hHfar := hHfar, jn := jn
           hJH := fun n x hx => (hjn n hx).1.1.1
           hJZ := fun n x hx => (hjn n hx).1.1.2
           hJC := fun n => Set.disjoint_left.2 fun x hx => (hjn n hx).1.2 }⟩


/-! ## Chain data (stems, stem shells, widths) -/

namespace JunctionFamily

variable {d} (jf : d.JunctionFamily)

/-- Start parameter of rectangle `n`. -/
def us : ℕ → ℝ
  | 0 => 0
  | n + 1 => (jf.jn n).t₁ / 3

/-- End parameter of rectangle `n`. -/
def ue (n : ℕ) : ℝ := 1 - (jf.jn n).ρ / 2

theorem us_succ (n : ℕ) : jf.us (n + 1) = (jf.jn n).t₁ / 3 := rfl

theorem us_nonneg (n : ℕ) : 0 ≤ jf.us n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact div_nonneg (jf.jn n).ht₁.le (by norm_num)

theorem us_le (n : ℕ) : jf.us n ≤ 1 / 6 := by
  cases n with
  | zero => show (0 : ℝ) ≤ 1 / 6; norm_num
  | succ n => show (jf.jn n).t₁ / 3 ≤ 1 / 6; linarith [(jf.jn n).ht₁2]

theorem ue_gt (n : ℕ) : 3 / 4 < jf.ue n := by
  show 3 / 4 < 1 - (jf.jn n).ρ / 2; linarith [(jf.jn n).hρ2]

theorem ue_lt_one (n : ℕ) : jf.ue n < 1 := by
  show 1 - (jf.jn n).ρ / 2 < 1; linarith [(jf.jn n).hρ]

theorem us_lt_ue (n : ℕ) : jf.us n < jf.ue n := by linarith [jf.us_le n, jf.ue_gt n]

/-- The stem of rectangle `n`: segment `n` over `[us n, ue n]`. -/
def stem (n : ℕ) : Set X := (fun u : ℝ => d.pt n u) '' Icc (jf.us n) (jf.ue n)

theorem isCompact_stem [T2Space X] (n : ℕ) : IsCompact (jf.stem n) :=
  d.isCompact_pt_image n (jf.us_nonneg n) (jf.ue_lt_one n).le

theorem mem_Icc_of_stem {n : ℕ} {u : ℝ} (hu : u ∈ Icc (jf.us n) (jf.ue n)) :
    u ∈ Icc (0 : ℝ) 1 :=
  ⟨(jf.us_nonneg n).trans hu.1, hu.2.trans (jf.ue_lt_one n).le⟩

theorem stem_subset_seg (n : ℕ) : jf.stem n ⊆ d.seg n := by
  rintro _ ⟨u, hu, rfl⟩; exact d.pt_mem_seg n (jf.mem_Icc_of_stem hu)

theorem disjoint_stem_seg {n m : ℕ} (hmn : m ≠ n) : Disjoint (jf.stem n) (d.seg m) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ hm
  have hu01 := jf.mem_Icc_of_stem hu
  by_cases h1 : m = n + 1
  · subst h1; exact d.pt_not_mem_seg_succ n hu01 (lt_of_le_of_lt hu.2 (jf.ue_lt_one n)) hm
  by_cases h2 : m + 1 = n
  · subst h2
    have : 0 < u := lt_of_lt_of_le (div_pos (jf.jn m).ht₁ (by norm_num)) hu.1
    exact d.pt_succ_not_mem_seg m hu01 this hm
  · exact Set.disjoint_left.1 (d.disjoint_seg_of_far (by omega)) (jf.stem_subset_seg n
      ⟨u, hu, rfl⟩) hm

end JunctionFamily

/-- Stem shells and rectangle widths for a junction family. -/
structure ChainData (jf : d.JunctionFamily) where
  /-- Shell around the stem of rectangle `n`. -/
  T : ℕ → Set X
  hTdisj : ∀ n m, n ≠ m → Disjoint (T n) (T m)
  hTseg : ∀ n m, n ≠ m → Disjoint (T n) (d.seg m)
  /-- Half-width of rectangle `n`. -/
  δ : ℕ → ℝ
  hδ : ∀ n, 0 < δ n
  hrect : ∀ n (z : ℂ), z.re ∈ Icc (jf.us n) (jf.ue n) → |z.im| ≤ δ n →
    d.toC n z ∈ (d.e n).target ∧ d.pt n z ∈ jf.H n ∩ T n
  hrectZ : ∀ n, d.rect n (jf.us n) (jf.ue n) (δ n) ⊆ connectedComponentIn (closure V)ᶜ x₀
  hrectC : ∀ n, 0 < n → Disjoint (d.rect n (jf.us n) (jf.ue n) (δ n)) d.clean
  hbox : ∀ n (z : ℂ), z.re ∈ Icc ((jf.jn n).t₁ / 3) (2 * (jf.jn n).t₁ / 3) →
    |z.im| ≤ δ (n + 1) → d.pt (n + 1) z ∈ d.J n (jf.jn n).ρ

theorem seg_zero_subset_ball : d.seg 0 ⊆ d.ψ.source ∩ d.ψ ⁻¹' ball (d.ψ p) d.r := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := d.mem_seg_iff.1 hx
  have hs := d.pt_mem_source 0 hu
  have he := d.e_pt 0 (d.toC_mem_target 0 hu)
  rw [d.he0] at hs he
  refine ⟨hs, ?_⟩
  show d.ψ (d.pt 0 u) ∈ ball (d.ψ p) d.r
  rw [he, d.toC_zero_eq, mem_ball, dist_eq_norm, show d.ψ p - (u : ℂ) * d.σ - d.ψ p =
    -((u * d.σ : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hu.1 d.hσ.le)]
  have := mul_le_of_le_one_left d.hσ.le hu.2
  linarith [d.hσr, d.hr]

theorem nonempty_chainData [T2Space X] [TopologicalSpace.MetrizableSpace X]
    (hZo : IsOpen (connectedComponentIn (closure V)ᶜ x₀))
    (hhalf : d.ψ.symm '' (ball (d.ψ p) d.r ∩ {u : ℂ | u.re < d.c}) ⊆
      connectedComponentIn (closure V)ᶜ x₀)
    (jf : d.JunctionFamily) : Nonempty (d.ChainData jf) := by
  -- stem shells
  obtain ⟨T, hTo, hstemT, hTE, hTdisj⟩ := exists_halfGap_open (K := jf.stem)
    (E := fun n => ⋃ m ∈ {m | m ≠ n}, d.seg m) jf.isCompact_stem
    (fun n => d.isClosed_iUnion_seg_of _)
    (fun n => Set.disjoint_iUnion₂_right.2 fun m hm => jf.disjoint_stem_seg hm)
  have hTdisj' : ∀ n m, n ≠ m → Disjoint (T n) (T m) := fun n m h =>
    hTdisj n m ((jf.stem_subset_seg m).trans (subset_biUnion_of_mem (u := d.seg) h.symm))
      ((jf.stem_subset_seg n).trans (subset_biUnion_of_mem (u := d.seg) h))
  have hTseg : ∀ n m, n ≠ m → Disjoint (T n) (d.seg m) := fun n m h =>
    (hTE n).mono_right (subset_biUnion_of_mem (u := d.seg) (Ne.symm h))
  -- the extra open constraint on rectangle `n`
  let Y : ℕ → Set X := fun n => match n with
    | 0 => d.ψ.source ∩ d.ψ ⁻¹' ball (d.ψ p) d.r
    | _ + 1 => connectedComponentIn (closure V)ᶜ x₀ ∩ d.cleanᶜ
  have hYo : ∀ n, IsOpen (Y n) := by
    intro n; cases n with
    | zero => exact d.ψ.isOpen_inter_preimage isOpen_ball
    | succ n => exact hZo.inter d.isClosed_clean.isOpen_compl
  have hsegY : ∀ n, d.seg n ⊆ Y n := by
    intro n; cases n with
    | zero => exact d.seg_zero_subset_ball
    | succ n =>
      exact fun x hx => ⟨d.hZ (n + 1) (Nat.succ_pos n) hx,
        fun hc => Set.disjoint_left.1 (d.disjoint_clean_seg (Nat.succ_pos n)) hc hx⟩
  -- rectangle widths
  have hw : ∀ n, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc (jf.us n) (jf.ue n) → |z.im| ≤ δ →
      d.toC n z ∈ (d.e n).target ∧ d.pt n z ∈ jf.H n ∩ T n ∩ Y n := by
    intro n
    refine exists_rect_width (((jf.hHo n).inter (hTo n)).inter (hYo n)) fun u hu => ?_
    have hu01 := jf.mem_Icc_of_stem hu
    refine ⟨d.toC_mem_target n hu01, ⟨jf.hsegH n (d.pt_mem_seg n hu01),
      hstemT n ⟨u, hu, rfl⟩⟩, hsegY n (d.pt_mem_seg n hu01)⟩
  choose δr hδr hδrw using hw
  -- box widths
  have hb : ∀ n, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc ((jf.jn n).t₁ / 3) (2 * (jf.jn n).t₁ / 3) →
      |z.im| ≤ δ → d.toC (n + 1) z ∈ (d.e (n + 1)).target ∧
        d.pt (n + 1) z ∈ d.J n (jf.jn n).ρ := by
    intro n
    refine exists_rect_width (d.isOpen_J n _) fun u hu => ?_
    have ht := (jf.jn n).ht₁
    have ht2 := (jf.jn n).ht₁2
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨d.toC_mem_target (n + 1) hu01, (jf.jn n).hmemJ u ⟨by linarith [hu.1],
      by linarith [hu.2]⟩⟩
  choose δb hδb hδbw using hb
  let δ : ℕ → ℝ := fun n => match n with
    | 0 => δr 0
    | n + 1 => min (δr (n + 1)) (δb n)
  have hδ : ∀ n, 0 < δ n := by
    intro n; cases n with
    | zero => exact hδr 0
    | succ n => exact lt_min (hδr (n + 1)) (hδb n)
  have hδle : ∀ n, δ n ≤ δr n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_left _ _
  have hrect' : ∀ n (z : ℂ), z.re ∈ Icc (jf.us n) (jf.ue n) → |z.im| ≤ δ n →
      d.toC n z ∈ (d.e n).target ∧ d.pt n z ∈ jf.H n ∩ T n ∩ Y n := fun n z hz hzi =>
    hδrw n z hz (hzi.trans (hδle n))
  refine ⟨{ T := T, hTdisj := hTdisj', hTseg := hTseg, δ := δ, hδ := hδ
            hrect := fun n z hz hzi => ⟨(hrect' n z hz hzi).1, (hrect' n z hz hzi).2.1⟩
            hrectZ := ?_, hrectC := ?_
            hbox := fun n z hz hzi => (hδbw n z hz (hzi.trans (min_le_right _ _))).2 }⟩
  · intro n
    cases n with
    | zero =>
      rintro x ⟨hxs, hre, him⟩
      have hY := (hrect' 0 _ (Ioo_subset_Icc_self hre) him.le).2.2
      rw [d.pt_e 0 hxs] at hY
      have hxs' : x ∈ d.ψ.source := by rw [← d.he0]; exact hxs
      refine hhalf ⟨d.ψ x, ⟨hY.2, ?_⟩, d.ψ.left_inv hxs'⟩
      have h1 : 0 < (d.rc 0 (d.e 0 x)).re := lt_of_le_of_lt (jf.us_nonneg 0) hre.1
      rw [d.rc_zero_re, d.he0] at h1
      show (d.ψ x).re < d.c
      have := d.hσ
      by_contra hc
      push Not at hc
      have : (d.c - (d.ψ x).re) / d.σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) d.hσ.le
      linarith
    | succ n =>
      exact d.rect_subset fun z hz hzi => (hrect' (n + 1) z hz hzi).2.2.1
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Set.disjoint_left.2 fun x hx =>
      (d.rect_subset (U := Y (m + 1)) fun z hz hzi => (hrect' (m + 1) z hz hzi).2.2) hx |>.2


/-! ## The pieces and their side functions -/

/-- Convexity of a box section `rc ∈ (u₁, u₂) × (-δ, δ)` intersected with a convex set. -/
theorem convex_box_inter {u₁ u₂ δ : ℝ} {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ {z : ℂ | z.re ∈ Ioo u₁ u₂ ∧ |z.im| < δ ∧ z ∈ S} := by
  have : {z : ℂ | z.re ∈ Ioo u₁ u₂ ∧ |z.im| < δ ∧ z ∈ S} =
      {z : ℂ | u₁ < z.re} ∩ {z | z.re < u₂} ∩ {z | z.im < δ} ∩ {z | -δ < z.im} ∩ S := by
    ext z; simp only [mem_ofPred_eq, mem_Ioo, abs_lt, mem_inter_iff]; tauto
  rw [this]
  exact ((((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (convex_halfSpace_im_lt _)).inter (convex_halfSpace_im_gt _)).inter hS

namespace JunctionFamily

variable {d} (jf : d.JunctionFamily)

/-- The raw side functions of the chain. -/
def raw : ℕ → X → ℝ :=
  interleave (fun n x => (d.rc n (d.e n x)).im) (fun n x => (jf.jn n).σJ (d.zeta n x))

/-- Off the ray, a point of a junction disk has its junction coordinate in the slit disk. -/
theorem zeta_mem_slitDisk {n : ℕ} {x : X} (hx : x ∈ d.J n (jf.jn n).ρ) (hxR : x ∉ d.ray) :
    d.zeta n x ∈ slitDisk (jf.jn n).ρ :=
  (((jf.jn n).hR x hx).1 hxR).1

end JunctionFamily

namespace ChainData

variable {d} {jf : d.JunctionFamily} (cd : d.ChainData jf)

/-- Rectangle `n`. -/
def Rect (n : ℕ) : Set X := d.rect n (jf.us n) (jf.ue n) (cd.δ n)

/-- The compact rectangle of segment `n + 1` cut out of the junction disk at `q n`. -/
def CR (n : ℕ) : Set X :=
  d.crect (n + 1) (2 * (jf.jn n).t₁ / 3) (jf.ue (n + 1)) (cd.δ (n + 1))

/-- The junction piece at `q n`. -/
def J' (n : ℕ) : Set X := d.J n (jf.jn n).ρ \ cd.CR n

/-- The chain of pieces. -/
def P : ℕ → Set X := interleave cd.Rect cd.J'

theorem Rect_subset (n : ℕ) : cd.Rect n ⊆ jf.H n ∩ cd.T n :=
  d.rect_subset fun z hz hzi => (cd.hrect n z hz hzi).2

theorem CR_subset (n : ℕ) : cd.CR n ⊆ cd.T (n + 1) := by
  refine d.crect_subset fun z hz hzi => (cd.hrect (n + 1) z ⟨?_, hz.2⟩ hzi).2.2
  rw [jf.us_succ]; linarith [hz.1, (jf.jn n).ht₁]

theorem isClosed_CR [T2Space X] (n : ℕ) : IsClosed (cd.CR n) := by
  refine (d.isCompact_crect (n + 1) fun z hz hzi => (cd.hrect (n + 1) z ⟨?_, hz.2⟩ hzi).1).isClosed
  rw [jf.us_succ]; linarith [hz.1, (jf.jn n).ht₁]

theorem J'_subset_J (n : ℕ) : cd.J' n ⊆ d.J n (jf.jn n).ρ := sdiff_subset

theorem isOpen_P [T2Space X] (i : ℕ) : IsOpen (cd.P i) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [P, interleave_two_mul]; exact d.isOpen_rect _ _ _ _
  · simp only [P, interleave_two_mul_add_one]
    exact (d.isOpen_J n _).sdiff (cd.isClosed_CR n)

theorem mem_ray_iff_of_mem_Rect {n : ℕ} {x : X} (hx : x ∈ cd.Rect n) :
    x ∈ d.ray ↔ (d.rc n (d.e n x)).im = 0 := by
  have hT := (cd.Rect_subset n hx).2
  obtain ⟨hxs, hre, him⟩ := hx
  constructor
  · intro hxR
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxR
    by_cases hmn : m = n
    · subst hmn
      obtain ⟨u, hu, rfl⟩ := d.mem_seg_iff.1 hm
      rw [d.e_pt m (d.toC_mem_target m hu), rc_toC, Complex.ofReal_im]
    · exact absurd hm (Set.disjoint_left.1 (cd.hTseg n m (Ne.symm hmn)) hT)
  · intro h0
    have hu : (d.rc n (d.e n x)).re ∈ Icc (0 : ℝ) 1 :=
      jf.mem_Icc_of_stem (Ioo_subset_Icc_self hre)
    have : x = d.pt n ((d.rc n (d.e n x)).re : ℂ) := by
      conv_lhs => rw [← d.pt_e n hxs]
      congr 1
      exact Complex.ext (by simp) (by simp [h0])
    rw [this]; exact d.seg_subset_ray n (d.pt_mem_seg n hu)

theorem Rect_subset_end (n : ℕ) : cd.Rect n ⊆ connectedComponentIn (closure V)ᶜ x₀ :=
  cd.hrectZ n

theorem P_subset_end (i : ℕ) : cd.P i ⊆ connectedComponentIn (closure V)ᶜ x₀ := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [P, interleave_two_mul]; exact cd.Rect_subset_end n
  · simp only [P, interleave_two_mul_add_one]; exact (cd.J'_subset_J n).trans (jf.hJZ n)

theorem P_far (i j : ℕ) (hij : i + 2 ≤ j) : Disjoint (cd.P i) (cd.P j) := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' j <;>
    simp only [P, interleave_two_mul, interleave_two_mul_add_one]
  · exact (cd.hTdisj a b (by omega)).mono (fun x hx => (cd.Rect_subset a hx).2)
      (fun x hx => (cd.Rect_subset b hx).2)
  · exact (jf.hHfar a (b + 1) (by omega)).mono (fun x hx => (cd.Rect_subset a hx).1)
      (fun x hx => (jf.hJH b (cd.J'_subset_J b hx)).2)
  · exact (jf.hHfar a b (by omega)).mono (fun x hx => (jf.hJH a (cd.J'_subset_J a hx)).1)
      (fun x hx => (cd.Rect_subset b hx).1)
  · exact (jf.hHfar a (b + 1) (by omega)).mono (fun x hx => (jf.hJH a (cd.J'_subset_J a hx)).1)
      (fun x hx => (jf.hJH b (cd.J'_subset_J b hx)).2)

theorem raw_cont (i : ℕ) : ContinuousOn (jf.raw i) (cd.P i \ d.ray) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [P, JunctionFamily.raw, interleave_two_mul]
    exact Complex.continuous_im.comp_continuousOn ((d.continuous_rc n).comp_continuousOn
      ((d.e n).continuousOn.mono fun x hx => hx.1.1))
  · simp only [P, JunctionFamily.raw, interleave_two_mul_add_one]
    exact (jf.jn n).hcont.comp ((d.continuousOn_zeta n).mono fun x hx => hx.1.1.1)
      fun x hx => jf.zeta_mem_slitDisk (cd.J'_subset_J n hx.1) hx.2

theorem raw_ne (i : ℕ) : ∀ x ∈ cd.P i \ d.ray, jf.raw i x ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [P, JunctionFamily.raw, interleave_two_mul]
    exact fun x hx h0 => hx.2 ((cd.mem_ray_iff_of_mem_Rect hx.1).2 h0)
  · simp only [P, JunctionFamily.raw, interleave_two_mul_add_one]
    exact fun x hx => (((jf.jn n).hR x (cd.J'_subset_J n hx.1)).1 hx.2).2

/-! ### Overlaps -/

/-- **I1.**  On `Rect n ∩ J' n` (chart `e n`) the two raw side functions agree or anti-agree. -/
theorem dich_even (n : ℕ) :
    (∀ x ∈ (cd.P (2 * n) ∩ cd.P (2 * n + 1)) \ d.ray,
      (0 < jf.raw (2 * n) x ↔ 0 < jf.raw (2 * n + 1) x)) ∨
    (∀ x ∈ (cd.P (2 * n) ∩ cd.P (2 * n + 1)) \ d.ray,
      (0 < jf.raw (2 * n) x ↔ jf.raw (2 * n + 1) x < 0)) := by
  simp only [P, JunctionFamily.raw, interleave_two_mul, interleave_two_mul_add_one]
  set j := jf.jn n with hj
  set S₁ : Set ℂ := {z : ℂ | z.re ∈ Ioo (jf.us n) (jf.ue n) ∧ |z.im| < cd.δ n ∧
    z ∈ ball (1 : ℂ) j.ρ ∩ {z | 0 < z.im}} with hS₁
  set S₂ : Set ℂ := {z : ℂ | z.re ∈ Ioo (jf.us n) (jf.ue n) ∧ |z.im| < cd.δ n ∧
    z ∈ ball (1 : ℂ) j.ρ ∩ {z | z.im < 0}} with hS₂
  set H₁ := (d.e n).source ∩ {x | d.rc n (d.e n x) ∈ S₁} with hH₁
  set H₂ := (d.e n).source ∩ {x | d.rc n (d.e n x) ∈ S₂} with hH₂
  have hc₁ : IsPreconnected H₁ := d.isPreconnected_rc_preimage n
    (convex_box_inter ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)))
    fun z hz => (cd.hrect n z (Ioo_subset_Icc_self hz.1) hz.2.1.le).1
  have hc₂ : IsPreconnected H₂ := d.isPreconnected_rc_preimage n
    (convex_box_inter ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)))
    fun z hz => (cd.hrect n z (Ioo_subset_Icc_self hz.1) hz.2.1.le).1
  have hball : ∀ x, x ∈ d.J n j.ρ → d.rc n (d.e n x) ∈ ball (1 : ℂ) j.ρ := fun x hx => by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hx.2
  have hJ : ∀ x, x ∈ (d.e n).source → d.rc n (d.e n x) ∈ ball (1 : ℂ) j.ρ → x ∈ d.J n j.ρ :=
    fun x hxs hx => ⟨hxs, by
      show ‖1 - d.rc n (d.e n x)‖ < j.ρ
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx; exact hx⟩
  -- the halves are in `Rect n ∩ J n` and off the ray
  have hHsub : ∀ x ∈ H₁ ∪ H₂, x ∈ cd.Rect n ∧ x ∈ d.J n j.ρ ∧ x ∉ d.ray := by
    rintro x (⟨hxs, hre, him, hb, hs⟩ | ⟨hxs, hre, him, hb, hs⟩) <;>
      refine ⟨⟨hxs, hre, him⟩, hJ x hxs hb, fun hxR => ?_⟩ <;>
      have := (cd.mem_ray_iff_of_mem_Rect ⟨hxs, hre, him⟩).1 hxR <;>
      simp only [mem_ofPred_eq] at hs <;> linarith
  have hsplit : ∀ x ∈ cd.Rect n, x ∈ d.J n j.ρ → x ∉ d.ray → x ∈ H₁ ∪ H₂ := by
    intro x hx hxJ hxR
    have h0 : (d.rc n (d.e n x)).im ≠ 0 := fun h => hxR ((cd.mem_ray_iff_of_mem_Rect hx).2 h)
    rcases h0.lt_or_gt with h | h
    · exact Or.inr ⟨hx.1, hx.2.1, hx.2.2, hball x hxJ, h⟩
    · exact Or.inl ⟨hx.1, hx.2.1, hx.2.2, hball x hxJ, h⟩
  have hU : (cd.Rect n ∩ cd.J' n) \ d.ray ⊆ H₁ ∪ H₂ := fun x hx =>
    hsplit x hx.1.1 (cd.J'_subset_J n hx.1.2) hx.2
  have hg : ContinuousOn (fun x => j.σJ (d.zeta n x)) (H₁ ∪ H₂) :=
    j.hcont.comp ((d.continuousOn_zeta n).mono fun x hx => (hHsub x hx).1.1)
      fun x hx => jf.zeta_mem_slitDisk (hHsub x hx).2.1 (hHsub x hx).2.2
  have hg0 : ∀ x ∈ H₁ ∪ H₂, j.σJ (d.zeta n x) ≠ 0 := fun x hx =>
    ((j.hR x (hHsub x hx).2.1).1 (hHsub x hx).2.2).2
  -- both signs, from the slit point `3ρ/4`
  have hboth : ∀ sgn : Bool, ∃ x ∈ H₁ ∪ H₂,
      (if sgn then j.σJ (d.zeta n x) < 0 else 0 < j.σJ (d.zeta n x)) := by
    intro sgn
    set s : ℝ := 3 * j.ρ / 4 with hs
    have hρ := j.hρ
    have hρ2 := j.hρ2
    have hu : (1 - s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set y := d.pt n ((1 - s : ℝ) : ℂ) with hy
    have hyR : y ∈ cd.Rect n := d.pt_mem_rect (cd.hδ n) hu
      ⟨by linarith [jf.us_le n], by show 1 - s < 1 - j.ρ / 2; linarith⟩
    have hyJ : y ∈ d.J n j.ρ := d.pt_mem_J n hu (by linarith)
    have hzy : d.zeta n y = (s : ℂ) := by
      rw [hy, d.zeta_pt n (d.toC_mem_target n hu)]; push_cast; ring
    obtain ⟨x, ⟨hxR, hxJ⟩, hxD, hxσ⟩ := d.exists_mem_of_zeta_nhds n
      ((d.isOpen_rect _ _ _ _).inter (d.isOpen_J n _)) ⟨hyR, hyJ⟩ hyR.1
      (Pr := fun ζ => ζ ∈ slitDisk j.ρ ∧ (if sgn then j.σJ ζ < 0 else 0 < j.σJ ζ))
      (by
        intro U hU
        rw [hzy] at hU
        have h := j.hslit s ⟨by linarith, by linarith⟩ U hU
        cases sgn
        · obtain ⟨ζ, ⟨hζU, hζD⟩, hζ⟩ := h.2; exact ⟨ζ, hζU, hζD, by simpa using hζ⟩
        · obtain ⟨ζ, ⟨hζU, hζD⟩, hζ⟩ := h.1; exact ⟨ζ, hζU, hζD, by simpa using hζ⟩)
    have hxnR : x ∉ d.ray := (j.hR x hxJ).2 ⟨hxD, by cases sgn <;> simp at hxσ <;>
      [exact hxσ.ne'; exact hxσ.ne]⟩
    exact ⟨x, hsplit x hxR hxJ hxnR, hxσ⟩
  obtain ⟨xn, hxn, hxn'⟩ := hboth true
  obtain ⟨xp, hxp, hxp'⟩ := hboth false
  exact sign_dichotomy (f := fun x => (d.rc n (d.e n x)).im) hU hc₁ hc₂
    (fun x hx => hx.2.2.2.2) (fun x hx => hx.2.2.2.2) hg hg0
    ⟨⟨xn, hxn, by simpa using hxn'⟩, ⟨xp, hxp, by simpa using hxp'⟩⟩


/-- **I2.**  On `J' n ∩ Rect (n + 1)` (chart `e (n + 1)`) the two raw side functions agree or
anti-agree.  The J′ cut confines the overlap to the box over `(t₁ / 3, 2 t₁ / 3)`. -/
theorem dich_odd (n : ℕ) :
    (∀ x ∈ (cd.P (2 * n + 1) ∩ cd.P (2 * n + 1 + 1)) \ d.ray,
      (0 < jf.raw (2 * n + 1) x ↔ 0 < jf.raw (2 * n + 1 + 1) x)) ∨
    (∀ x ∈ (cd.P (2 * n + 1) ∩ cd.P (2 * n + 1 + 1)) \ d.ray,
      (0 < jf.raw (2 * n + 1) x ↔ jf.raw (2 * n + 1 + 1) x < 0)) := by
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
  simp only [P, JunctionFamily.raw, interleave_two_mul, interleave_two_mul_add_one]
  set j := jf.jn n with hj
  have ht := j.ht₁
  have ht2 := j.ht₁2
  set m := n + 1 with hm
  set S₁ : Set ℂ := {z : ℂ | z.re ∈ Ioo (j.t₁ / 3) (2 * j.t₁ / 3) ∧ |z.im| < cd.δ m ∧
    z ∈ {z : ℂ | 0 < z.im}} with hS₁
  set S₂ : Set ℂ := {z : ℂ | z.re ∈ Ioo (j.t₁ / 3) (2 * j.t₁ / 3) ∧ |z.im| < cd.δ m ∧
    z ∈ {z : ℂ | z.im < 0}} with hS₂
  set H₁ := (d.e m).source ∩ {x | d.rc m (d.e m x) ∈ S₁} with hH₁
  set H₂ := (d.e m).source ∩ {x | d.rc m (d.e m x) ∈ S₂} with hH₂
  have hIcc : ∀ {u : ℝ}, u ∈ Icc (j.t₁ / 3) (2 * j.t₁ / 3) → u ∈ Icc (jf.us m) (jf.ue m) :=
    fun hu => ⟨by rw [hm, jf.us_succ]; exact hu.1, by linarith [hu.2, jf.ue_gt m]⟩
  have hIoo : ∀ {u : ℝ}, u ∈ Ioo (j.t₁ / 3) (2 * j.t₁ / 3) → u ∈ Ioo (jf.us m) (jf.ue m) :=
    fun hu => ⟨by rw [hm, jf.us_succ]; exact hu.1, by linarith [hu.2, jf.ue_gt m]⟩
  have hc₁ : IsPreconnected H₁ := d.isPreconnected_rc_preimage m
    (convex_box_inter (convex_halfSpace_im_gt 0))
    fun z hz => (cd.hrect m z (hIcc (Ioo_subset_Icc_self hz.1)) hz.2.1.le).1
  have hc₂ : IsPreconnected H₂ := d.isPreconnected_rc_preimage m
    (convex_box_inter (convex_halfSpace_im_lt 0))
    fun z hz => (cd.hrect m z (hIcc (Ioo_subset_Icc_self hz.1)) hz.2.1.le).1
  -- the box is in `Rect m` and in `J n`
  set Y := d.rect m (j.t₁ / 3) (2 * j.t₁ / 3) (cd.δ m) with hY
  have hYR : Y ⊆ cd.Rect m := fun x hx => ⟨hx.1, hIoo hx.2.1, hx.2.2⟩
  have hYJ : Y ⊆ d.J n j.ρ := d.rect_subset fun z hz hzi => cd.hbox n z hz hzi
  have hsplit : ∀ x ∈ Y, x ∉ d.ray → x ∈ H₁ ∪ H₂ := by
    intro x hx hxR
    have h0 : (d.rc m (d.e m x)).im ≠ 0 := fun h =>
      hxR ((cd.mem_ray_iff_of_mem_Rect (hYR hx)).2 h)
    rcases h0.lt_or_gt with h | h
    · exact Or.inr ⟨hx.1, hx.2.1, hx.2.2, h⟩
    · exact Or.inl ⟨hx.1, hx.2.1, hx.2.2, h⟩
  have hHY : H₁ ∪ H₂ ⊆ Y := by
    rintro x (⟨hxs, hre, him, -⟩ | ⟨hxs, hre, him, -⟩) <;> exact ⟨hxs, hre, him⟩
  have hHR : ∀ x ∈ H₁ ∪ H₂, x ∉ d.ray := by
    rintro x (hx | hx) hxR <;>
      have := (cd.mem_ray_iff_of_mem_Rect (hYR (hHY (by first | exact Or.inl hx |
        exact Or.inr hx)))).1 hxR
    · have := hx.2.2.2; simp only [mem_ofPred_eq] at this; linarith
    · have := hx.2.2.2; simp only [mem_ofPred_eq] at this; linarith
  -- the overlap lies in the box
  have hU : (cd.J' n ∩ cd.Rect m) \ d.ray ⊆ H₁ ∪ H₂ := by
    rintro x ⟨⟨hxJ', hxs, hre, him⟩, hxR⟩
    refine hsplit x ⟨hxs, ⟨?_, ?_⟩, him⟩ hxR
    · have := hre.1; rwa [hm, jf.us_succ] at this
    · by_contra hge
      push Not at hge
      apply hxJ'.2
      refine ⟨d.rc m (d.e m x), ⟨⟨hge, hre.2.le⟩, him.le⟩, d.pt_e m hxs⟩
  have hg : ContinuousOn (fun x => j.σJ (d.zeta n x)) (H₁ ∪ H₂) :=
    j.hcont.comp ((d.continuousOn_zeta n).mono fun x hx => (hYJ (hHY hx)).1)
      fun x hx => jf.zeta_mem_slitDisk (hYJ (hHY hx)) (hHR x hx)
  have hg0 : ∀ x ∈ H₁ ∪ H₂, j.σJ (d.zeta n x) ≠ 0 := fun x hx =>
    ((j.hR x (hYJ (hHY hx))).1 (hHR x hx)).2
  have hf0 : ∀ x ∈ H₁ ∪ H₂, (d.rc m (d.e m x)).im ≠ 0 := by
    rintro x (hx | hx)
    · exact (show (0 : ℝ) < _ from hx.2.2.2).ne'
    · exact (show _ < (0 : ℝ) from hx.2.2.2).ne
  -- both signs, from the arc point `t₁ / 2`
  have hboth : ∀ sgn : Bool, ∃ x ∈ H₁ ∪ H₂,
      (if sgn then j.σJ (d.zeta n x) < 0 else 0 < j.σJ (d.zeta n x)) := by
    intro sgn
    have hu : (j.t₁ / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set y := d.pt m ((j.t₁ / 2 : ℝ) : ℂ) with hy
    have hyY : y ∈ Y := d.pt_mem_rect (cd.hδ m) hu ⟨by linarith, by linarith⟩
    obtain ⟨x, hxY, hxD, hxσ⟩ := d.exists_mem_of_zeta_nhds n
      (d.isOpen_rect _ _ _ _) hyY (hYJ hyY).1
      (Pr := fun ζ => ζ ∈ slitDisk j.ρ ∧ (if sgn then j.σJ ζ < 0 else 0 < j.σJ ζ))
      (by
        intro U hU
        have h := j.harc (j.t₁ / 2) ⟨by linarith, by linarith⟩ U hU
        cases sgn
        · obtain ⟨ζ, ⟨hζU, hζD⟩, hζ⟩ := h.2; exact ⟨ζ, hζU, hζD, by simpa using hζ⟩
        · obtain ⟨ζ, ⟨hζU, hζD⟩, hζ⟩ := h.1; exact ⟨ζ, hζU, hζD, by simpa using hζ⟩)
    have hxnR : x ∉ d.ray := (j.hR x (hYJ hxY)).2 ⟨hxD, by cases sgn <;> simp at hxσ <;>
      [exact hxσ.ne'; exact hxσ.ne]⟩
    exact ⟨x, hsplit x hxY hxnR, hxσ⟩
  obtain ⟨xn, hxn, hxn'⟩ := hboth true
  obtain ⟨xp, hxp, hxp'⟩ := hboth false
  have hd := sign_dichotomy (f := fun x => (d.rc m (d.e m x)).im) hU hc₁ hc₂
    (fun x hx => hx.2.2.2) (fun x hx => hx.2.2.2) hg hg0
    ⟨⟨xn, hxn, by simpa using hxn'⟩, ⟨xp, hxp, by simpa using hxp'⟩⟩
  rcases hd with h | h
  · exact Or.inl fun x hx => (h x hx).symm
  · exact Or.inr fun x hx => pos_iff_neg_comm (hf0 x (hU hx)) (hg0 x (hU hx)) (h x hx)

/-! ### Coverage of the ray -/

/-- Points of segment `n` past `ue n` lie in the junction piece `J' n`. -/
theorem pt_mem_J' (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hue : jf.ue n ≤ u) :
    d.pt n u ∈ cd.J' n := by
  refine ⟨d.pt_mem_J n hu ?_, fun hCR => ?_⟩
  · have := (jf.jn n).hρ; have : 1 - (jf.jn n).ρ / 2 ≤ u := hue; linarith
  · exact Set.disjoint_left.1 (cd.hTseg (n + 1) n (by omega)) (cd.CR_subset n hCR)
      (d.pt_mem_seg n hu)

theorem ray_diff_subset_iUnion : d.ray \ {p} ⊆ ⋃ i, cd.P i := by
  rintro x ⟨hxR, hxp⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxR
  obtain ⟨u, hu, rfl⟩ := d.mem_seg_iff.1 hn
  -- the tail of segment `n`
  have htail : jf.ue n ≤ u → d.pt n u ∈ ⋃ i, cd.P i := fun h =>
    mem_iUnion.2 ⟨2 * n + 1, by simpa [P] using cd.pt_mem_J' n hu h⟩
  -- the middle of segment `n`
  have hmid : jf.us n < u → u < jf.ue n → d.pt n u ∈ ⋃ i, cd.P i := fun h1 h2 =>
    mem_iUnion.2 ⟨2 * n, by simpa [P, Rect] using d.pt_mem_rect (cd.hδ n) hu ⟨h1, h2⟩⟩
  by_cases hue : jf.ue n ≤ u
  · exact htail hue
  push Not at hue
  cases n with
  | zero =>
    refine hmid (lt_of_le_of_ne hu.1 fun h => hxp ?_) hue
    simp only [mem_singleton_iff, ← h]
    exact_mod_cast d.pt_zero_zero
  | succ m =>
    set j := jf.jn m
    by_cases hlt : u < 2 * j.t₁ / 3
    · refine mem_iUnion.2 ⟨2 * m + 1, ?_⟩
      simp only [P, interleave_two_mul_add_one]
      refine ⟨j.hmemJ u ⟨hu.1, by linarith [j.ht₁]⟩, ?_⟩
      rintro ⟨z, hz, hzu⟩
      have htgt : d.toC (m + 1) z ∈ (d.e (m + 1)).target :=
        (cd.hrect (m + 1) z ⟨by rw [jf.us_succ]; linarith [hz.1.1, j.ht₁], hz.1.2⟩ hz.2).1
      have := congrArg (d.e (m + 1)) hzu
      rw [d.e_pt _ htgt, d.e_pt _ (d.toC_mem_target _ hu)] at this
      have hz' := d.toC_injective _ this
      have := hz.1.1
      rw [hz', Complex.ofReal_re] at this
      linarith
    · push Not at hlt
      exact hmid (by rw [jf.us_succ]; linarith [j.ht₁]) hue

/-! ### The corner at `p` -/

/-- The corner radius: inside `ball (ψ p) κ`, only `Rect 0` lives, and its left half is all of
`Rect 0`'s trace there. -/
def κ : ℝ := min d.ρ (min (d.σ * jf.ue 0) (d.σ * cd.δ 0))

theorem κ_pos : 0 < cd.κ :=
  lt_min d.hρ (lt_min (mul_pos d.hσ (by linarith [jf.ue_gt 0])) (mul_pos d.hσ (cd.hδ 0)))

theorem κ_le_ρ : cd.κ ≤ d.ρ := min_le_left _ _

theorem κ_le_r : cd.κ ≤ d.r := by linarith [cd.κ_le_ρ, d.hρσ, d.hσr, d.hr]

theorem ball_κ_subset_target : ball (d.ψ p) cd.κ ⊆ d.ψ.target :=
  (ball_subset_ball cd.κ_le_r).trans d.hbtgt

theorem symm_mem_clean {z : ℂ} (hz : z ∈ ball (d.ψ p) cd.κ) : d.ψ.symm z ∈ d.clean :=
  ⟨z, closedBall_subset_closedBall cd.κ_le_ρ (ball_subset_closedBall hz), rfl⟩

theorem P_disjoint_clean {i : ℕ} (hi : 0 < i) : Disjoint (cd.P i) d.clean := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [P, interleave_two_mul]; exact cd.hrectC n (by omega)
  · simp only [P, interleave_two_mul_add_one]
    exact (jf.hJC n).mono_left (cd.J'_subset_J n)

theorem e_zero_symm {z : ℂ} (hz : z ∈ ball (d.ψ p) cd.κ) :
    d.ψ.symm z ∈ (d.e 0).source ∧ d.e 0 (d.ψ.symm z) = z := by
  rw [d.he0]; exact ⟨d.ψ.map_target (cd.ball_κ_subset_target hz),
    d.ψ.right_inv (cd.ball_κ_subset_target hz)⟩

theorem corner_ray {z : ℂ} (hz : z ∈ ball (d.ψ p) cd.κ) (hzR : d.ψ.symm z ∈ d.ray) :
    z.im = (d.ψ p).im ∧ z.re ≤ d.c := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hzR
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · obtain ⟨u, hu, hzu⟩ := d.mem_seg_iff.1 hm
    have h := congrArg (d.e 0) hzu
    rw [(cd.e_zero_symm hz).2, d.e_pt 0 (d.toC_mem_target 0 hu), d.toC_zero_eq] at h
    have h2 : d.ψ p - (u : ℂ) * d.σ = d.ψ p - ((u * d.σ : ℝ) : ℂ) := by push_cast; ring
    rw [h, h2, Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, sub_zero,
      d.hψre]
    exact ⟨rfl, sub_le_self _ (mul_nonneg hu.1 d.hσ.le)⟩
  · exact absurd hm (Set.disjoint_left.1 (d.disjoint_clean_seg hpos) (cd.symm_mem_clean hz))

theorem corner_rect {z : ℂ} (hz : z ∈ ball (d.ψ p) cd.κ) (hzre : z.re < d.c) :
    d.ψ.symm z ∈ cd.Rect 0 := by
  obtain ⟨hs, he⟩ := cd.e_zero_symm hz
  have hdist : ‖z - d.ψ p‖ < cd.κ := by rwa [mem_ball, dist_eq_norm] at hz
  have hre := Complex.abs_re_le_norm (z - d.ψ p)
  have him := Complex.abs_im_le_norm (z - d.ψ p)
  rw [Complex.sub_re, d.hψre] at hre
  rw [Complex.sub_im] at him
  have hκ1 : cd.κ ≤ d.σ * jf.ue 0 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : cd.κ ≤ d.σ * cd.δ 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hσ := d.hσ
  refine ⟨hs, ?_, ?_⟩ <;> rw [he]
  · rw [d.rc_zero_re]
    refine ⟨?_, ?_⟩
    · show jf.us 0 < _; exact div_pos (by linarith) hσ
    · rw [div_lt_iff₀ hσ]
      linarith [neg_abs_le (z.re - d.c)]
  · rw [d.rc_zero_im, abs_div, abs_of_pos hσ, div_lt_iff₀ hσ, abs_sub_comm]
    linarith

theorem corner_rayIn {z : ℂ} (hz : z ∈ ball (d.ψ p) cd.κ) (hzre : z.re < d.c)
    (hzim : z.im = (d.ψ p).im) : d.ψ.symm z ∈ d.ray :=
  (cd.mem_ray_iff_of_mem_Rect (cd.corner_rect hz hzre)).2 (by
    rw [(cd.e_zero_symm hz).2, d.rc_zero_im, hzim, sub_self, zero_div])

theorem corner_raw {z : ℂ} (hz : z ∈ ball (d.ψ p) cd.κ) :
    jf.raw 0 (d.ψ.symm z) = ((d.ψ p).im - z.im) / d.σ := by
  simp only [JunctionFamily.raw, interleave_zero]
  rw [(cd.e_zero_symm hz).2, d.rc_zero_im]

end ChainData

/-- **The side partition along the anchored ray.**  An open `W ⊆ Z` containing `ray \ {p}`
and a corner radius `κ`; inside `ball (ψ p) κ` the ray is the leftward radius, and for each
initial sign `s₀ = ±1` there are open disjoint `A, B` with `A ∪ B = W \ ray`, which inside
`ball (ψ p) κ` are the two halves `s₀ (y₀ - im) ≷ 0` of the left half-disk. -/
theorem exists_side_partition [T2Space X] [TopologicalSpace.MetrizableSpace X]
    (hZo : IsOpen (connectedComponentIn (closure V)ᶜ x₀))
    (hhalf : d.ψ.symm '' (ball (d.ψ p) d.r ∩ {u : ℂ | u.re < d.c}) ⊆
      connectedComponentIn (closure V)ᶜ x₀) :
    ∃ (W : Set X) (κ : ℝ), IsOpen W ∧ W ⊆ connectedComponentIn (closure V)ᶜ x₀ ∧
      d.ray \ {p} ⊆ W ∧ 0 < κ ∧ κ ≤ d.r ∧
      (∀ z ∈ ball (d.ψ p) κ, d.ψ.symm z ∈ d.ray → z.im = (d.ψ p).im ∧ z.re ≤ d.c) ∧
      (∀ z ∈ ball (d.ψ p) κ, z.re < d.c → z.im = (d.ψ p).im → d.ψ.symm z ∈ d.ray) ∧
      ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
        A ∪ B = W \ d.ray ∧
        (∀ z ∈ ball (d.ψ p) κ, d.ψ.symm z ∈ A → 0 < s₀ * ((d.ψ p).im - z.im)) ∧
        (∀ z ∈ ball (d.ψ p) κ, d.ψ.symm z ∈ B → s₀ * ((d.ψ p).im - z.im) < 0) ∧
        (∀ z ∈ ball (d.ψ p) κ, z.re < d.c → 0 < s₀ * ((d.ψ p).im - z.im) →
          d.ψ.symm z ∈ A) ∧
        (∀ z ∈ ball (d.ψ p) κ, z.re < d.c → s₀ * ((d.ψ p).im - z.im) < 0 →
          d.ψ.symm z ∈ B) := by
  obtain ⟨jf⟩ := d.nonempty_junctionFamily hZo
  obtain ⟨cd⟩ := d.nonempty_chainData hZo hhalf jf
  have hσ := d.hσ
  refine ⟨⋃ i, cd.P i, cd.κ, isOpen_iUnion cd.isOpen_P, iUnion_subset cd.P_subset_end,
    cd.ray_diff_subset_iUnion, cd.κ_pos, cd.κ_le_r, fun z hz h => cd.corner_ray hz h,
    fun z hz h1 h2 => cd.corner_rayIn hz h1 h2, fun s₀ hs₀ => ?_⟩
  have hdich : ∀ i, (∀ x ∈ (cd.P i ∩ cd.P (i + 1)) \ d.ray,
      (0 < jf.raw i x ↔ 0 < jf.raw (i + 1) x)) ∨
      (∀ x ∈ (cd.P i ∩ cd.P (i + 1)) \ d.ray, (0 < jf.raw i x ↔ jf.raw (i + 1) x < 0)) := by
    intro i
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' i
    · exact cd.dich_even n
    · exact cd.dich_odd n
  obtain ⟨s, hs0, hspm, hagree⟩ := exists_chain_flips hdich cd.raw_ne s₀ hs₀
  have hsne : ∀ i, s i ≠ 0 := fun i => by rcases hspm i with h | h <;> rw [h] <;> norm_num
  set σ : ℕ → X → ℝ := fun i x => s i * jf.raw i x with hσdef
  have hσc : ∀ i, ContinuousOn (σ i) (cd.P i \ d.ray) := fun i =>
    continuousOn_const.mul (cd.raw_cont i)
  have hσ0 : ∀ i, ∀ x ∈ cd.P i \ d.ray, σ i x ≠ 0 := fun i x hx =>
    mul_ne_zero (hsne i) (cd.raw_ne i x hx)
  obtain ⟨hAo, hBo, hAB, hABW⟩ := sidePartition_of_chain d.isClosed_ray cd.isOpen_P hσc hσ0
    cd.P_far hagree
  -- inside the corner ball, only piece `0` lives
  have hpiece : ∀ z ∈ ball (d.ψ p) cd.κ, ∀ i, d.ψ.symm z ∈ cd.P i → i = 0 := by
    intro z hz i hi
    by_contra h
    exact Set.disjoint_left.1 (cd.P_disjoint_clean (Nat.pos_of_ne_zero h)) hi
      (cd.symm_mem_clean hz)
  have hσ0eq : ∀ z ∈ ball (d.ψ p) cd.κ,
      σ 0 (d.ψ.symm z) = s₀ * ((d.ψ p).im - z.im) / d.σ := by
    intro z hz
    simp only [hσdef, hs0, cd.corner_raw hz]; ring
  have hP0 : ∀ z ∈ ball (d.ψ p) cd.κ, z.re < d.c → (d.ψ p).im ≠ z.im →
      d.ψ.symm z ∈ cd.P 0 \ d.ray := fun z hz hre him =>
    ⟨by simpa [ChainData.P] using cd.corner_rect hz hre, fun hR => him (cd.corner_ray hz hR).1.symm⟩
  refine ⟨chainPos d.ray cd.P σ, chainNeg d.ray cd.P σ, hBo, hAo, hAB.symm,
    by rw [union_comm, hABW], ?_, ?_, ?_, ?_⟩
  · intro z hz hA
    obtain ⟨i, hi, hσi⟩ := mem_iUnion.1 hA
    obtain rfl := hpiece z hz i hi.1
    rw [hσ0eq z hz] at hσi
    exact (div_pos_iff_of_pos_right hσ).1 hσi
  · intro z hz hB
    obtain ⟨i, hi, hσi⟩ := mem_iUnion.1 hB
    obtain rfl := hpiece z hz i hi.1
    rw [hσ0eq z hz] at hσi
    by_contra hc
    push Not at hc
    exact absurd hσi (not_lt.2 (div_nonneg hc hσ.le))
  · intro z hz hre hpos
    have hx := hP0 z hz hre (fun h => by rw [h, sub_self, mul_zero] at hpos; exact lt_irrefl _ hpos)
    refine (mem_chainPos_iff cd.P_far hagree hx).2 ?_
    show 0 < σ 0 (d.ψ.symm z)
    rw [hσ0eq z hz]; exact div_pos hpos hσ
  · intro z hz hre hneg
    have hx := hP0 z hz hre (fun h => by rw [h, sub_self, mul_zero] at hneg; exact lt_irrefl _ hneg)
    refine (mem_chainNeg_iff hσ0 cd.P_far hagree hx).2 ?_
    show σ 0 (d.ψ.symm z) < 0
    rw [hσ0eq z hz]; exact div_neg_of_neg_of_pos hneg hσ

end AnchoredRayData

end Uniformization

end

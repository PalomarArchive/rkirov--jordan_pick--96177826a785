/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.ProperRay
public import Uniformization.Surface.Fill.Collapse

@[expose] public section

/-!
# The cutting ray anchored at a frontier point

`nonempty_properRayData` (`Fill/ProperRay.lean`) builds a proper, simple chart-polyline ray in
an end `Z = connectedComponentIn (closure V)ᶜ x₀`, but starting at a point `z₀` of the *open*
end.  `TubeData` needs the ray edge to start at a frontier point `p ∈ frontier Z`.  This file
joins the boundary-entry radius (`Fill/BoundaryEntry.lean`) to the proper ray, producing an
`AnchoredRayData`: a ℕ-indexed chart polyline whose segment `0` is the leftward radius
`[ψ p, ψ p − σ]` of a half-disk chart `ψ` at `p`, and whose segments `n ≥ 1` lie in `Z`.

**Join by last exit — no change to the ray recursion.**  Let `S` be the image of the full
entry radius `[ψ p, ψ p − r/2]` and start the proper ray at `z₀ := ψ.symm (ψ p − r/2) ∈ S`.

* By `hescX` only finitely many segments meet the compact `S`; let `m` be the last one
  (`Nat.findGreatest`).
* On segment `m`, the parameters `u ∈ [0,1]` landing in `S` form a compact set; let `u*` be
  its supremum and `q` the corresponding point.  `u* < 1`, since otherwise `q` would be the
  start of segment `m + 1`, which misses `S`.  As the ray lies in `Z` and `p ∉ Z`, `q ≠ p`,
  so `q = ψ.symm (ψ p − σ)` with `0 < σ ≤ r/2`.
* The new ray is `[ψ p, ψ p − σ]` (in `ψ`), then the remainder of segment `m` after `u*`,
  then segments `m + 1, m + 2, …`.  Nothing after `q` returns to `S`, which gives
  simplicity; the shells are re-derived from the old ones (cut down by `Sᶜ`), and segment
  `0`'s shell is the complement of the closed tail `⋃ₖ seg (m + 1 + k)`.

The ray tail is closed because the segment family is locally finite (`hescX` plus local
compactness), which also yields the corollaries the collar construction wants: the ray is
closed in `X`, contains `p`, and lies in `Z` away from `p`.
-/

open Set Metric Topology Filter

noncomputable section

namespace Uniformization

open Rado

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- A sequence with two prescribed initial terms followed by a given sequence. -/
def anchorSeq {α : Type*} (x₀ x₁ : α) (f : ℕ → α) : ℕ → α
  | 0 => x₀
  | 1 => x₁
  | k + 2 => f k

omit [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A family of sets escaping every compact set is locally finite (in a locally compact
space). -/
theorem locallyFinite_of_escape [LocallyCompactSpace X] {T : ℕ → Set X}
    (h : ∀ K : Set X, IsCompact K → ∃ N : ℕ, ∀ n ≥ N, Disjoint (T n) K) :
    LocallyFinite T := by
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨N, hN⟩ := h K hKc
  refine ⟨K, hKx, (Set.finite_lt_nat N).subset fun n hn => ?_⟩
  by_contra hlt
  have hn' : (T n ∩ K).Nonempty := hn
  rw [(hN n (not_lt.mp hlt)).inter_eq] at hn'
  exact Set.not_nonempty_empty hn'

omit [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The image of a chart segment is compact. -/
theorem isCompact_chartSeg {e : OpenPartialHomeomorph X ℂ} {a b : ℂ}
    (h : segment ℝ a b ⊆ e.target) : IsCompact (e.symm '' segment ℝ a b) := by
  have hs : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  exact hs.image_of_continuousOn (e.continuousOn_symm.mono h)

/-- **A cutting ray anchored at a frontier point `p` of the end
`Z = connectedComponentIn (closure V)ᶜ x₀`.**

A ℕ-indexed chart polyline (segment `n` is `(e n).symm '' segment ℝ (a n) (b n)`) with:

* the half-disk chart `ψ` at `p` kept as data (`exists_halfdisk_chart`'s normal form);
* segment `0` the leftward radius `[ψ p, ψ p − σ]` of `ψ`, `0 < σ ≤ r/2`;
* the per-segment fields of `SimpleRayData` (`hab`, `htgt`, `hchain`, `hadj`, `hfar`,
  `hshell`), with `hZ` weakened at `p` (`hZ0`, `hZ`);
* ambient escape `hescX` (as in `ProperRayData`);
* local cleanliness at `p`: the chart disk `ψ.symm '' closedBall (ψ p) ρ`, `0 < ρ < σ`,
  meets no segment `n ≥ 1`. -/
structure AnchoredRayData (V : Set X) (x₀ p : X) where
  /-- The half-disk chart at `p`. -/
  ψ : OpenPartialHomeomorph X ℂ
  hψ : ψ ∈ riemannAtlas X
  hpψ : p ∈ ψ.source
  /-- The half-disk radius. -/
  r : ℝ
  hr : 0 < r
  /-- The frontier level: `closure V ↔ {c ≤ re}` on the disk. -/
  c : ℝ
  hψre : (ψ p).re = c
  hbtgt : ball (ψ p) r ⊆ ψ.target
  hclos : ∀ z ∈ ball (ψ p) r, (ψ.symm z ∈ closure V ↔ c ≤ z.re)
  /-- `p` is a frontier point of the end. -/
  hpZ : p ∈ frontier (connectedComponentIn (closure V)ᶜ x₀)
  /-- The chart carrying the `n`-th segment. -/
  e : ℕ → OpenPartialHomeomorph X ℂ
  he : ∀ n, e n ∈ riemannAtlas X
  /-- Start endpoint of the `n`-th segment (in the chart). -/
  a : ℕ → ℂ
  /-- End endpoint of the `n`-th segment (in the chart). -/
  b : ℕ → ℂ
  /-- The length of the entry radius. -/
  σ : ℝ
  hσ : 0 < σ
  hσr : σ ≤ r / 2
  he0 : e 0 = ψ
  ha0 : a 0 = ψ p
  hb0 : b 0 = ψ p - (σ : ℂ)
  hab : ∀ n, a n ≠ b n
  htgt : ∀ n, segment ℝ (a n) (b n) ⊆ (e n).target
  /-- Segment `0` lies in `Z` apart from its start point `p`. -/
  hZ0 : (e 0).symm '' segment ℝ (a 0) (b 0) \ {p} ⊆ connectedComponentIn (closure V)ᶜ x₀
  /-- Every later segment lies in `Z`. -/
  hZ : ∀ n, 0 < n → (e n).symm '' segment ℝ (a n) (b n) ⊆ connectedComponentIn (closure V)ᶜ x₀
  hchain : ∀ n, (e n).symm (b n) = (e (n + 1)).symm (a (n + 1))
  hadj : ∀ n, (e n).symm '' segment ℝ (a n) (b n)
      ∩ (e (n + 1)).symm '' segment ℝ (a (n + 1)) (b (n + 1)) ⊆ {(e n).symm (b n)}
  hfar : ∀ m n, m + 2 ≤ n → Disjoint ((e m).symm '' segment ℝ (a m) (b m))
      ((e n).symm '' segment ℝ (a n) (b n))
  hshell : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧
      (e n).symm '' (segment ℝ (a n) (b n)) ⊆ U ∧
      ∀ m : ℕ, (U ∩ (e m).symm '' (segment ℝ (a m) (b m))).Nonempty →
        (m + 1 = n ∨ m = n ∨ n + 1 = m)
  hescX : ∀ K : Set X, IsCompact K →
      ∃ N : ℕ, ∀ n ≥ N, Disjoint ((e n).symm '' segment ℝ (a n) (b n)) K
  /-- The radius of the clean disk at `p`. -/
  ρ : ℝ
  hρ : 0 < ρ
  hρσ : ρ < σ
  hclean : ∀ n, 0 < n →
      Disjoint (ψ.symm '' closedBall (ψ p) ρ) ((e n).symm '' segment ℝ (a n) (b n))

namespace AnchoredRayData

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

variable {V : Set X} {x₀ p : X} (d : AnchoredRayData V x₀ p)

/-- The `n`-th segment of the ray, as a subset of `X`. -/
def seg (n : ℕ) : Set X := (d.e n).symm '' segment ℝ (d.a n) (d.b n)

/-- The total image of the ray. -/
def ray : Set X := ⋃ n, d.seg n

theorem ray_eq : d.ray = ⋃ n, (d.e n).symm '' segment ℝ (d.a n) (d.b n) := rfl

theorem isCompact_seg (n : ℕ) : IsCompact (d.seg n) := isCompact_chartSeg (d.htgt n)

/-- The segment family is locally finite. -/
theorem locallyFinite_seg : LocallyFinite d.seg := by
  have : LocallyCompactSpace X := Rado.locallyCompactSpace
  exact locallyFinite_of_escape d.hescX

/-- The union of the segments of index `≥ k` is closed. -/
theorem isClosed_iUnion_seg_ge [T2Space X] (k : ℕ) :
    IsClosed (⋃ n, ⋃ (_ : k ≤ n), d.seg n) := by
  refine (d.locallyFinite_seg.subset fun n => iUnion_subset fun _ => subset_rfl).isClosed_iUnion
    fun n => ?_
  by_cases h : k ≤ n
  · simpa [h] using (d.isCompact_seg n).isClosed
  · simp [h]

/-- The ray is closed in `X`. -/
theorem isClosed_ray [T2Space X] : IsClosed d.ray :=
  d.locallyFinite_seg.isClosed_iUnion fun n => (d.isCompact_seg n).isClosed

/-- The ray starts at `p`. -/
theorem start_eq : (d.e 0).symm (d.a 0) = p := by
  rw [d.he0, d.ha0]; exact d.ψ.left_inv d.hpψ

theorem mem_ray : p ∈ d.ray :=
  mem_iUnion.mpr ⟨0, ⟨d.a 0, left_mem_segment ℝ _ _, d.start_eq⟩⟩

/-- The ray lies in `Z` away from `p`. -/
theorem ray_diff_subset : d.ray \ {p} ⊆ connectedComponentIn (closure V)ᶜ x₀ := by
  rintro y ⟨hy, hyp⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact d.hZ0 ⟨hn, hyp⟩
  · exact d.hZ n hpos hn

end AnchoredRayData

/-- **Existence of an anchored ray, for a given half-disk chart.**  Given the half-disk
normal form `ψ` at a frontier point `p` of the end `Z` (as produced by
`exists_halfdisk_chart`), with `closure V` compact and `closure Z` noncompact, there is an
`AnchoredRayData` whose chart data is exactly `ψ, r, c`.

Proof by last exit from the entry radius; see the module docstring. -/
theorem nonempty_anchoredRayData_of_halfdisk [T2Space X] [ConnectedSpace X]
    {V : Set X} {x₀ p : X} (hVcl : IsCompact (closure V))
    (hZnc : ¬ IsCompact (closure (connectedComponentIn (closure V)ᶜ x₀)))
    (hpZ : p ∈ frontier (connectedComponentIn (closure V)ᶜ x₀))
    {ψ : OpenPartialHomeomorph X ℂ} (hψ : ψ ∈ riemannAtlas X) (hpψ : p ∈ ψ.source)
    {r c : ℝ} (hr : 0 < r) (hψre : (ψ p).re = c) (hbtgt : ball (ψ p) r ⊆ ψ.target)
    (hclos : ∀ z ∈ ball (ψ p) r, (ψ.symm z ∈ closure V ↔ c ≤ z.re)) :
    ∃ d : AnchoredRayData V x₀ p, d.ψ = ψ ∧ d.r = r ∧ d.c = c := by
  classical
  have : LocallyCompactSpace X := Rado.locallyCompactSpace
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  set Z := connectedComponentIn (closure V)ᶜ x₀ with hZdef
  have hZo : IsOpen Z := isClosed_closure.isOpen_compl.connectedComponentIn
  have hpnZ : p ∉ Z := by
    have h := hpZ; rw [hZo.frontier_eq] at h; exact h.2
  have hHZ := halfdisk_image_subset_end hr hpψ hbtgt hclos hpZ
  have hpsymm : ψ.symm (ψ p) = p := ψ.left_inv hpψ
  -- points of the leftward radius
  have hball' : ∀ t : ℝ, 0 ≤ t → t < r → ψ p - (t : ℂ) ∈ ball (ψ p) r := by
    intro t ht htr
    rw [mem_ball, dist_eq_norm, show ψ p - (t : ℂ) - ψ p = -(t : ℂ) by ring, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact htr
  have hleftZ : ∀ t : ℝ, 0 < t → t < r → ψ.symm (ψ p - (t : ℂ)) ∈ Z := by
    intro t ht htr
    refine hHZ ⟨_, ⟨hball' t ht.le htr, ?_⟩, rfl⟩
    simp only [mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re, hψre]
    linarith
  set w : ℂ := ψ p - ((r / 2 : ℝ) : ℂ) with hw
  have hsegball : segment ℝ (ψ p) w ⊆ ball (ψ p) r :=
    (convex_ball (ψ p) r).segment_subset (mem_ball_self hr)
      (hball' (r / 2) (by linarith) (by linarith))
  have hrad : ∀ u ∈ segment ℝ (ψ p) w, ∃ t : ℝ, 0 ≤ t ∧ t ≤ r / 2 ∧ u = ψ p - (t : ℂ) := by
    intro u hu
    rw [segment_eq_image'] at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    refine ⟨θ * (r / 2), mul_nonneg hθ.1 (by linarith),
      mul_le_of_le_one_left (by linarith) hθ.2, ?_⟩
    simp only [hw, Complex.real_smul]; push_cast; ring
  -- the compact entry radius `S` and the base point `z₀ = ψ.symm w`
  set S : Set X := ψ.symm '' segment ℝ (ψ p) w with hSdef
  have hScpt : IsCompact S := isCompact_chartSeg (hsegball.trans hbtgt)
  have hScl : IsClosed S := hScpt.isClosed
  have hz₀ : ψ.symm w ∈ Z := hleftZ (r / 2) (by linarith) (by linarith)
  obtain ⟨D⟩ := nonempty_properRayData hVcl hZnc hz₀
  set T : ℕ → Set X := fun n => (D.e n).symm '' segment ℝ (D.a n) (D.b n) with hTdef
  have hTcl : ∀ n, IsClosed (T n) := fun n => (isCompact_chartSeg (D.htgt n)).isClosed
  -- the last segment meeting `S`
  obtain ⟨N, hN⟩ := D.hescX S hScpt
  let P : ℕ → Prop := fun n => (T n ∩ S).Nonempty
  have hP0 : P 0 := ⟨ψ.symm w, ⟨D.a 0, left_mem_segment _ _ _, D.hstart⟩,
    ⟨w, right_mem_segment _ _ _, rfl⟩⟩
  set m := Nat.findGreatest P N with hmdef
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le N) hP0
  have hmax : ∀ n, m < n → Disjoint (T n) S := by
    intro n hn
    by_cases hnN : n ≤ N
    · have := Nat.findGreatest_is_greatest hn hnN
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp this)
    · exact hN n (by omega)
  -- the last parameter on segment `m` landing in `S`
  set φ : ℝ → X := fun u => (D.e m).symm (AffineMap.lineMap (D.a m) (D.b m) u) with hφdef
  have hlm : ∀ u ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (D.a m) (D.b m) u ∈ segment ℝ (D.a m) (D.b m) :=
    fun u hu => by rw [segment_eq_image_lineMap]; exact ⟨u, hu, rfl⟩
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (D.e m).continuousOn_symm.comp (AffineMap.lineMap_continuous.continuousOn)
      (fun u hu => D.htgt m (hlm u hu))
  set Tset : Set ℝ := Icc 0 1 ∩ φ ⁻¹' S with hTset
  have hTsetc : IsCompact Tset :=
    isCompact_Icc.of_isClosed_subset (hφc.preimage_isClosed_of_isClosed isClosed_Icc hScl)
      inter_subset_left
  have hTsetne : Tset.Nonempty := by
    obtain ⟨x, ⟨y, hy, rfl⟩, hxS⟩ := hPm
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨u, hu, hxS⟩
  set us := sSup Tset with husdef
  have husmem : us ∈ Tset := hTsetc.sSup_mem hTsetne
  have husge : ∀ u ∈ Tset, u ≤ us := fun u hu => le_csSup hTsetc.bddAbove hu
  set y' : ℂ := AffineMap.lineMap (D.a m) (D.b m) us with hy'def
  have hqS : (D.e m).symm y' ∈ S := husmem.2
  have hqT : (D.e m).symm y' ∈ T m := ⟨y', hlm us husmem.1, rfl⟩
  have hus1 : us ≠ 1 := by
    intro h
    have hq : (D.e m).symm y' ∈ T (m + 1) := by
      rw [hy'def, h, AffineMap.lineMap_apply_one, D.hchain m]
      exact mem_image_of_mem _ (left_mem_segment _ _ _)
    exact Set.disjoint_left.mp (hmax (m + 1) (Nat.lt_succ_self m)) hq hqS
  have hqZ : (D.e m).symm y' ∈ Z := D.hZ m hqT
  -- the hit point is `ψ.symm (ψ p − σ)` with `0 < σ ≤ r/2`
  obtain ⟨y, hyseg, hyq⟩ := hqS
  obtain ⟨σ, hσ0, hσr, rfl⟩ := hrad y hyseg
  have hσpos : 0 < σ := by
    rcases hσ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hqp : (D.e m).symm y' = p := by rw [← hyq, ← h]; simpa using hpsymm
      exact hpnZ (hqp ▸ hqZ)
  set b0 : ℂ := ψ p - (σ : ℂ) with hb0def
  have hseg0sub : segment ℝ (ψ p) b0 ⊆ segment ℝ (ψ p) w :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hyseg
  have hT0S : ψ.symm '' segment ℝ (ψ p) b0 ⊆ S := image_mono hseg0sub
  -- the remainder of segment `m`
  have hseg1sub : segment ℝ y' (D.b m) ⊆ segment ℝ (D.a m) (D.b m) :=
    (convex_segment _ _).segment_subset (hlm us husmem.1) (right_mem_segment _ _ _)
  have hT1T : (D.e m).symm '' segment ℝ y' (D.b m) ⊆ T m := image_mono hseg1sub
  have hT1S : ∀ x ∈ (D.e m).symm '' segment ℝ y' (D.b m), x ∈ S → x = ψ.symm b0 := by
    rintro _ ⟨v, hv, rfl⟩ hvS
    rw [segment_eq_image_lineMap] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    have hs : AffineMap.lineMap y' (D.b m) t =
        AffineMap.lineMap (D.a m) (D.b m) (us + t * (1 - us)) := by
      simp only [hy'def, AffineMap.lineMap_apply_module]; module
    have hus01 := husmem.1
    have h1 : 0 ≤ t * (1 - us) := mul_nonneg ht.1 (by linarith [hus01.2])
    have h2 : t * (1 - us) ≤ 1 - us := mul_le_of_le_one_left (by linarith [hus01.2]) ht.2
    rw [hs] at hvS ⊢
    have hle := husge _ ⟨⟨by linarith [hus01.1], by linarith⟩, hvS⟩
    have heq : us + t * (1 - us) = us := le_antisymm hle (by linarith)
    rw [heq, hyq]
  have hqb0 : (D.e m).symm y' = ψ.symm b0 := hyq.symm
  -- the tail `⋃ₖ T (m + 1 + k)` is closed
  have hlf : LocallyFinite T := locallyFinite_of_escape D.hescX
  set Wt : Set X := ⋃ k, T (m + 1 + k) with hWt
  have hWtcl : IsClosed Wt :=
    (hlf.comp_injective (add_right_injective (m + 1))).isClosed_iUnion fun k => hTcl _
  have hSWt : Disjoint S Wt := by
    refine Set.disjoint_iUnion_right.mpr fun k => (hmax _ (by omega)).symm
  -- the new ray
  let e' := anchorSeq ψ (D.e m) (fun k => D.e (m + 1 + k))
  let a' := anchorSeq (ψ p) y' (fun k => D.a (m + 1 + k))
  let b' := anchorSeq b0 (D.b m) (fun k => D.b (m + 1 + k))
  have hT'1W : ∀ n, 0 < n → (e' n).symm '' segment ℝ (a' n) (b' n) ⊆
      (D.e m).symm '' segment ℝ y' (D.b m) ∪ Wt := by
    intro n hn
    rcases n with _ | _ | k
    · omega
    · exact subset_union_left
    · exact fun x hx => Or.inr (mem_iUnion.mpr ⟨k, hx⟩)
  have hWZ : (D.e m).symm '' segment ℝ y' (D.b m) ∪ Wt ⊆ Z := by
    rintro x (hx | hx)
    · exact D.hZ m (hT1T hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx; exact D.hZ _ hk
  -- local cleanliness at `p`
  obtain ⟨ρ, hρ, hρσ, hρclean⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < σ ∧
      Disjoint (ψ.symm '' closedBall (ψ p) ρ) ((D.e m).symm '' segment ℝ y' (D.b m) ∪ Wt) := by
    have hWcl : IsClosed ((D.e m).symm '' segment ℝ y' (D.b m) ∪ Wt) :=
      (isCompact_chartSeg (hseg1sub.trans (D.htgt m))).isClosed.union hWtcl
    have hpW : p ∉ (D.e m).symm '' segment ℝ y' (D.b m) ∪ Wt := fun h => hpnZ (hWZ h)
    have hcont : ContinuousAt ψ.symm (ψ p) :=
      ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds (ψ.map_source hpψ))
    have hnhds : ψ.symm ⁻¹' ((D.e m).symm '' segment ℝ y' (D.b m) ∪ Wt)ᶜ ∈ 𝓝 (ψ p) :=
      hcont.preimage_mem_nhds (hpsymm.symm ▸ hWcl.isOpen_compl.mem_nhds hpW)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨min (ε / 2) (σ / 2), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    refine hεsub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) ?_))
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨
    { ψ := ψ, hψ := hψ, hpψ := hpψ, r := r, hr := hr, c := c, hψre := hψre
      hbtgt := hbtgt, hclos := hclos, hpZ := hpZ, e := e', a := a', b := b'
      σ := σ, hσ := hσpos, hσr := hσr, he0 := rfl, ha0 := rfl, hb0 := rfl
      ρ := ρ, hρ := hρ, hρσ := hρσ, he := ?_, hab := ?_, htgt := ?_, hZ0 := ?_, hZ := ?_
      hchain := ?_, hadj := ?_, hfar := ?_, hshell := ?_, hescX := ?_, hclean := ?_ },
    rfl, rfl, rfl⟩
  · -- he
    intro n; rcases n with _ | _ | k
    · exact hψ
    · exact D.he m
    · exact D.he _
  · -- hab
    intro n; rcases n with _ | _ | k
    · show ψ p ≠ ψ p - (σ : ℂ)
      intro h
      have : (σ : ℂ) = 0 := by linear_combination h
      exact hσpos.ne' (Complex.ofReal_eq_zero.mp this)
    · show y' ≠ D.b m
      rw [hy'def, Ne, AffineMap.lineMap_eq_right_iff, not_or]
      exact ⟨D.hab m, hus1⟩
    · exact D.hab _
  · -- htgt
    intro n; rcases n with _ | _ | k
    · exact hseg0sub.trans (hsegball.trans hbtgt)
    · exact hseg1sub.trans (D.htgt m)
    · exact D.htgt _
  · -- hZ0
    rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
    obtain ⟨t, ht0, htr, rfl⟩ := hrad u (hseg0sub hu)
    rcases ht0.lt_or_eq with h | h
    · exact hleftZ t h (by linarith)
    · exfalso; apply hne; show ψ.symm (ψ p - (t : ℂ)) = p; rw [← h]; simpa using hpsymm
  · -- hZ
    intro n hn x hx
    exact hWZ (hT'1W n hn hx)
  · -- hchain
    intro n; rcases n with _ | _ | k
    · exact hqb0.symm
    · exact D.hchain m
    · exact D.hchain _
  · -- hadj
    intro n; rcases n with _ | _ | k
    · rintro x ⟨hx0, hx1⟩
      exact hT1S x hx1 (hT0S hx0)
    · rintro x ⟨hx1, hx2⟩
      exact D.hadj m ⟨hT1T hx1, hx2⟩
    · exact D.hadj _
  · -- hfar
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals try omega
    · exact (hSWt.mono_left hT0S).mono_right (fun x hx => mem_iUnion.mpr ⟨j, hx⟩)
    · exact (D.hfar m (m + 1 + j) (by omega)).mono_left hT1T
    · exact D.hfar _ _ (by omega)
  · -- hshell
    intro n; rcases n with _ | _ | k
    · refine ⟨Wtᶜ, hWtcl.isOpen_compl, fun x hx => Set.disjoint_left.mp hSWt (hT0S hx), ?_⟩
      intro j hj
      rcases j with _ | _ | j
      · omega
      · omega
      · exfalso
        obtain ⟨x, hxU, hx⟩ := hj
        exact hxU (mem_iUnion.mpr ⟨j, hx⟩)
    · obtain ⟨U, hUo, hUT, hU⟩ := D.hshell m
      refine ⟨U, hUo, hT1T.trans hUT, ?_⟩
      intro j hj
      rcases j with _ | _ | j
      · omega
      · omega
      · have := hU (m + 1 + j) hj
        omega
    · obtain ⟨U, hUo, hUT, hU⟩ := D.hshell (m + 1 + k)
      refine ⟨U ∩ Sᶜ, hUo.inter hScl.isOpen_compl,
        fun x hx => ⟨hUT hx, fun hxS => Set.disjoint_left.mp (hmax _ (by omega)) hx hxS⟩, ?_⟩
      intro j hj
      rcases j with _ | _ | j
      · exfalso
        obtain ⟨x, ⟨-, hxS⟩, hx⟩ := hj
        exact hxS (hT0S hx)
      · obtain ⟨x, ⟨hxU, -⟩, hx⟩ := hj
        have := hU m ⟨x, hxU, hT1T hx⟩
        omega
      · obtain ⟨x, ⟨hxU, -⟩, hx⟩ := hj
        have := hU (m + 1 + j) ⟨x, hxU, hx⟩
        omega
  · -- hescX
    intro K hK
    obtain ⟨M, hM⟩ := D.hescX K hK
    refine ⟨M + 2, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact hM _ (by omega)
  · -- hclean
    intro n hn
    exact hρclean.mono_right (hT'1W n hn)

/-- **Existence of an anchored ray from the hypotheses of `exists_end_collapse`.**  For any
frontier point `p` of the end `Z = connectedComponentIn (closure V)ᶜ x`, there is an
`AnchoredRayData` starting at `p`.  The half-disk chart comes from `exists_halfdisk_chart`
(via the collar dichotomy), and the noncompactness of `closure Z` from
`not_isCompact_closure_end`. -/
theorem nonempty_anchoredRayData [T2Space X] [ConnectedSpace X]
    {V : Set X} (hVo : IsOpen V) (hVcl : IsCompact (closure V)) {f : X → ℝ} {c : ℝ}
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ) (hWnc : ¬ IsCompact (connectedComponentIn Vᶜ x))
    {p : X} (hpZ : p ∈ frontier (connectedComponentIn (closure V)ᶜ x)) :
    Nonempty (AnchoredRayData V x p) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  obtain ⟨A', hA'o, hfrA', hpos, -, -⟩ := exists_collar_dichotomy hdich hfc
  have hpV : p ∈ frontier V := frontier_component_compl_closure_subset hpZ
  obtain ⟨e, he, hpe, F, hFan, hFre, hFd⟩ := hchart p hpV
  obtain ⟨ψ, hψ, r, hr, hpψ, hψre, hbtgt, -, hclos⟩ :=
    exists_halfdisk_chart hA'o hpos (hfrA' hpV) (hfc p hpV) he hpe hFan hFre hFd
  obtain ⟨d, -⟩ := nonempty_anchoredRayData_of_halfdisk hVcl
    (not_isCompact_closure_end hVo hfc hchart hdich hx hWnc) hpZ hψ hpψ hr hψre hbtgt hclos
  exact ⟨d⟩

end Uniformization

end

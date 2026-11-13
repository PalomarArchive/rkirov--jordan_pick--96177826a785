/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.TubeBuild
public import Uniformization.Surface.Fill.TubeSets
public import Uniformization.Surface.Fill.TubeCorner
public import Uniformization.Surface.Fill.Collapse

@[expose] public section

/-!
# The per-end collapse and the retraction onto `closure V` (design lemma L10)

This file closes the geometric gap of `Fill/Collapse.lean`.

* `nonempty_rayCollar_of_end` (**L10**) — for every end `Z` of `(closure V)ᶜ` and *every*
  periodic parametrisation `γ` of its frontier circle, a `RayCollar` with `p = γ 0`.  This is
  the hypothesis `hA` of `exists_end_collapse_of_rayCollar` (`Fill/RayCollar.lean`).
* `exists_end_collapse` — the per-end collapse, now proved.
* `exists_retraction_onto_closure` — the retraction onto `closure V`, by composing the
  finitely many collapses (unchanged; moved here from `Fill/Collapse.lean` because its input
  `exists_end_collapse` now depends on the ray construction, which imports `Collapse.lean`).

## The wiring of L10

`anchored ray → exists_side_partition (L6–L9) → corner (C2, L2) → N → L1 + L0 → TubeData →
RayCollar`:

1. `nonempty_anchoredRayData` gives a ray `d` anchored at `p = γ 0` with its half-disk chart
   `ψ`; `exists_side_partition` gives `W`, the corner radius `κ` and, per initial sign, the
   side partition `A ⊔ B = W \ ray`.
2. `exists_gamma_vertical` (C2) with `r' = κ / 2` gives `ε`.  The initial sign is chosen so
   that `A` is the half `{(im - y₀) (um - y₀) > 0}`, the side of `γ '' [0, ε]`
   (`um = (ψ (γ ε)).im`).
3. `corner_facts` (L2) on the corner box of width `κ / 2` gives `Q` and the corner
   hypotheses of L1.
4. `N := Q ∪ closure u`, where `u` is an open set with `closure u ⊆ W` around the closed set
   `ray \ ψ.symm '' ball (ψ p) (κ / 2)` (normality).  Near `p` the ray is the leftward radius,
   whose punctured part lies in the interior of `Q`; this gives `hNnhds`.
5. `nonempty_tubeData_of_sides_W` (L1 + L0) and `nonempty_rayCollar_of_tubeData`.
-/

open Set Metric Topology Filter Function

noncomputable section

namespace Uniformization

open Rado

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- The sign bookkeeping of the initial flip: with `s₀ = -sign k`, the sign of `s₀ (y₀ - y)`
is the sign of `(y - y₀) k`. -/
theorem flip_sign_aux {k y y₀ : ℝ} (hk : k ≠ 0) :
    (0 < (if 0 < k then (-1 : ℝ) else 1) * (y₀ - y) ↔ 0 < (y - y₀) * k) ∧
    ((if 0 < k then (-1 : ℝ) else 1) * (y₀ - y) < 0 ↔ (y - y₀) * k < 0) := by
  split_ifs with h
  · constructor
    · constructor
      · intro h'; exact mul_pos (by linarith) h
      · intro h'; have := (pos_iff_pos_of_mul_pos h').2 h; linarith
    · constructor
      · intro h'; exact mul_neg_of_neg_of_pos (by linarith) h
      · intro h'
        have : y - y₀ < 0 := by
          by_contra hc; push Not at hc; exact absurd h' (not_lt.2 (mul_nonneg hc h.le))
        linarith
  · have hk' : k < 0 := lt_of_le_of_ne (not_lt.1 h) hk
    constructor
    · constructor
      · intro h'; exact mul_pos_of_neg_of_neg (by linarith) hk'
      · intro h'
        have : y - y₀ < 0 := by
          by_contra hc; push Not at hc
          exact absurd h' (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hc hk'.le))
        linarith
    · constructor
      · intro h'; exact mul_neg_of_pos_of_neg (by linarith) hk'
      · intro h'
        have : 0 < y - y₀ := by
          by_contra hc; push Not at hc
          exact absurd h' (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos hc hk'.le))
        linarith

/-- **L10: a ray collar for every parametrisation of every end's frontier circle.**  Under the
hypotheses of `exists_end_collapse`, for the end `Z = connectedComponentIn (closure V)ᶜ x` and
any continuous `1`-periodic `γ` parametrising `frontier Z` injectively on `[0, 1)`, there is a
`RayCollar X Z (frontier Z) γ (γ 0)`.  This is the hypothesis `hA` of
`exists_end_collapse_of_rayCollar`. -/
theorem nonempty_rayCollar_of_end [T2Space X] [ConnectedSpace X]
    {V : Set X} (hVo : IsOpen V) (hVcl : IsCompact (closure V)) {f : X → ℝ} {c : ℝ}
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ) (hWnc : ¬ IsCompact (connectedComponentIn Vᶜ x))
    (γ : ℝ → X) (hγc : Continuous γ) (hγp : Function.Periodic γ 1)
    (hγr : Set.range γ = frontier (connectedComponentIn (closure V)ᶜ x))
    (hγi : Set.InjOn γ (Set.Ico (0 : ℝ) 1)) :
    Nonempty (RayCollar X (connectedComponentIn (closure V)ᶜ x)
      (frontier (connectedComponentIn (closure V)ᶜ x)) γ (γ 0)) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  have : SecondCountableTopology X := Rado.secondCountableTopology_of_riemannSurface
  have : LocallyCompactSpace X := Rado.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace X := inferInstance
  have : NormalSpace X := inferInstance
  set Z := connectedComponentIn (closure V)ᶜ x with hZdef
  have hZo : IsOpen Z := isClosed_closure.isOpen_compl.connectedComponentIn
  have hZCZ : Disjoint Z (frontier Z) := by
    rw [hZo.frontier_eq]; exact disjoint_sdiff_right
  set p := γ 0 with hp
  have hpZ : p ∈ frontier Z := hγr ▸ ⟨0, rfl⟩
  -- the anchored ray and its side partition
  obtain ⟨d⟩ := nonempty_anchoredRayData hVo hVcl hfc hchart hdich hx hWnc hpZ
  have hhalf := halfdisk_image_subset_end d.hr d.hpψ d.hbtgt d.hclos d.hpZ
  obtain ⟨hfr, hZre⟩ := halfdisk_corner_inputs d.hr d.hpψ d.hbtgt d.hclos d.hpZ
  obtain ⟨W, κ, hWo, hWZ, hRW, hκ, hκr, hcR, hcRin, hside⟩ := d.exists_side_partition hZo hhalf
  set ψ := d.ψ with hψ
  set y₀ := (ψ p).im with hy₀
  -- the circle near `p` (C2)
  obtain ⟨ε, hε, hfact, hmono⟩ := exists_gamma_vertical hγc hγp hγr.le hγi rfl d.hpψ hfr
    (r' := κ / 2) (by linarith) (by linarith)
  have hε0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith [hε.1], hε.1.le⟩
  have hεm : ε ∈ Icc (-ε) ε := ⟨by linarith [hε.1], le_rfl⟩
  have hεn : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith [hε.1]⟩
  set um := (ψ (γ ε)).im with hum
  set up := (ψ (γ (-ε))).im with hup
  have hclose : ∀ t ∈ Icc (-ε) ε, |(ψ (γ t)).im - y₀| < κ / 2 := fun t ht => by
    have h := (hfact t ht).2.1
    rw [mem_ball, dist_eq_norm] at h
    have := Complex.abs_im_le_norm (ψ (γ t) - ψ p)
    rw [Complex.sub_im] at this
    linarith
  have hopp : (up - y₀) * (um - y₀) < 0 := by
    have := gamma_side_neg hmono hεn (by linarith [hε.1])
    simpa only [← hp] using this
  have humy : um - y₀ ≠ 0 := fun h => by rw [h, mul_zero] at hopp; exact lt_irrefl _ hopp
  -- the initial sign
  set s₀ : ℝ := if 0 < um - y₀ then -1 else 1 with hs₀
  have hs₀pm : s₀ = 1 ∨ s₀ = -1 := by
    rw [hs₀]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  obtain ⟨A, B, hAo, hBo, hAB, hABW, hAside, hBside, hAin, hBin⟩ := hside s₀ hs₀pm
  have hsg := fun z : ℂ => flip_sign_aux (y := z.im) (y₀ := y₀) humy
  -- the corner box (L2)
  have hOtgt : ball (ψ p) κ ⊆ ψ.target := (ball_subset_ball hκr).trans d.hbtgt
  have hKO : cornerBox d.c (κ / 2) um up ⊆ ball (ψ p) κ :=
    (cornerBox_subset_ball d.hψre (hclose ε hεm) (hclose (-ε) hεn)).trans
      (ball_subset_ball (by linarith))
  obtain ⟨hQc, -, hQsub, hAΓ, hBΓ, hΓmA, hΓpB, hNp⟩ := corner_facts (Z := Z) (A := A) (B := B)
    (R := d.ray) hγc hγp hp.symm hε.1 (by linarith : (0 : ℝ) < κ / 2)
    (fun t ht => (hfact t ht).1) (fun t ht => (hfact t ht).2.2) hmono isOpen_ball hOtgt hKO
    hZre (fun z hz hzA => ((hsg z).1.1 (hAside z hz hzA)).le)
    (fun z hz hzB => ((hsg z).2.1 (hBside z hz hzB)).le)
    (fun z hz hre h => hAin z hz hre ((hsg z).1.2 h))
    (fun z hz hre h => hBin z hz hre ((hsg z).2.2 h))
    (fun z hz hre him => hcRin z hz hre him)
  set Q := ψ.symm '' cornerBox d.c (κ / 2) um up with hQ
  -- the closed neighbourhood `N`
  have hBo' : IsOpen (ψ.symm '' ball (ψ p) (κ / 2)) :=
    ψ.isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_ball (by linarith)).trans hOtgt)
  have hpB : p ∈ ψ.symm '' ball (ψ p) (κ / 2) :=
    ⟨ψ p, mem_ball_self (by linarith), ψ.left_inv d.hpψ⟩
  have hR''W : d.ray \ ψ.symm '' ball (ψ p) (κ / 2) ⊆ W := fun r hr =>
    hRW ⟨hr.1, fun h => hr.2 (by rw [mem_singleton_iff.1 h]; exact hpB)⟩
  obtain ⟨u, huo, hRu, hcu⟩ := normal_exists_closure_subset
    (d.isClosed_ray.sdiff hBo') hWo hR''W
  set N := Q ∪ closure u with hN
  have hAW : A ⊆ W := fun y hy => (hABW ▸ (subset_union_left hy : y ∈ A ∪ B)).1
  have hBW : B ⊆ W := fun y hy => (hABW ▸ (subset_union_right hy : y ∈ A ∪ B)).1
  refine nonempty_rayCollar_of_tubeData (Classical.choice ?_)
  refine nonempty_tubeData_of_sides_W (W := W) (N := N) hZCZ hγc hγp hγr hγi hp.symm hε.1
    (by linarith [hε.2]) d.isClosed_ray d.mem_ray d.ray_diff_subset hWZ hAo hBo hAB hABW
    (hQc.isClosed.union isClosed_closure) ?_ ?_ (hNp.mono fun y hy hyZ => Or.inl (hy hyZ))
    ((inter_subset_inter_left _ (closure_mono inter_subset_left)).trans hAΓ)
    ((inter_subset_inter_left _ (closure_mono inter_subset_left)).trans hBΓ)
    (hΓmA N subset_union_left) (hΓpB N subset_union_left)
  · -- `N` is covered
    rintro y (hyQ | hyu)
    · rcases hQsub hyQ with ((hA | hB) | hR) | hΓ
      · exact Or.inl (Or.inl (hAW hA))
      · exact Or.inl (Or.inl (hBW hB))
      · exact Or.inl (Or.inr hR)
      · exact Or.inr hΓ
    · exact Or.inl (Or.inl (hcu hyu))
  · -- `N` is a neighbourhood of every ray point other than `p`
    rintro r ⟨hrR, hrp⟩
    by_cases hrB : r ∈ ψ.symm '' ball (ψ p) (κ / 2)
    · obtain ⟨z, hz, rfl⟩ := hrB
      have hzκ : z ∈ ball (ψ p) κ := ball_subset_ball (by linarith) hz
      obtain ⟨hzim, hzre⟩ := hcR z hzκ hrR
      have hzre' : z.re < d.c := by
        refine lt_of_le_of_ne hzre fun h => hrp ?_
        have : z = ψ p := Complex.ext (by rw [h, d.hψre]) hzim
        rw [mem_singleton_iff, this]; exact ψ.left_inv d.hpψ
      have hzdist : ‖z - ψ p‖ < κ / 2 := by rwa [mem_ball, dist_eq_norm] at hz
      have hre := Complex.abs_re_le_norm (z - ψ p)
      rw [Complex.sub_re, d.hψre] at hre
      -- an open box around `z` inside the corner box
      set O' : Set ℂ := Ioo (d.c - κ / 2) d.c ×ℂ Ioo (min um up) (max um up) with hO'
      have hzO' : z ∈ O' := by
        refine Complex.mem_reProdIm.2 ⟨⟨by linarith [neg_abs_le (z.re - d.c)], hzre'⟩, ?_⟩
        rw [hzim]
        rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨min_lt_of_left_lt (by linarith), lt_max_of_lt_right (by linarith)⟩
        · exact ⟨min_lt_of_right_lt (by linarith), lt_max_of_lt_left (by linarith)⟩
      have hO'K : O' ⊆ cornerBox d.c (κ / 2) um up := by
        intro w hw
        obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hw
        exact Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self h1,
          Ioo_subset_Icc_self h2⟩
      have hO'o : IsOpen O' := isOpen_Ioo.reProdIm isOpen_Ioo
      have hzt : z ∈ ψ.target := hOtgt hzκ
      refine mem_of_superset ((ψ.isOpen_inter_preimage hO'o).mem_nhds
        ⟨ψ.map_target hzt, show ψ (ψ.symm z) ∈ O' by rw [ψ.right_inv hzt]; exact hzO'⟩) ?_
      rintro y ⟨hys, hyO'⟩
      exact Or.inl ⟨ψ y, hO'K hyO', ψ.left_inv hys⟩
    · exact mem_of_superset (huo.mem_nhds (hRu ⟨hrR, hrB⟩))
        (subset_closure.trans subset_union_right)

/-- **Per-end collapse (W7 L5.5–L6).**  For a
complement end `Z = connectedComponentIn (closure V)ᶜ x` whose *containing component of
`Vᶜ` is noncompact*, there is a
continuous self-map `h` fixing everything outside `Z` and mapping all of `Z`
into `closure V` (in fact onto the single frontier circle `frontier Z ⊆
frontier V`).  Constructed by cutting `Z` along an escaping ray, Tietze-extending
the angular coordinate of the periodic frontier parametrisation, and composing
with the parametrisation.

## The hypothesis `hWnc`, and why `¬ IsCompact Z` will not do

This theorem previously assumed only `¬ IsCompact Z`.  **That is not enough — the
statement is false under it.**  Counterexample:

> `X = ℂ`, `V = {z | 1 < ‖z‖ < 2}`, `c = 0`.  On `{1/2 < ‖z‖ < 3/2}` put `f = log ‖z‖`,
> on `{3/2 < ‖z‖ < 3}` put `f = log 2 - log ‖z‖`; `A` is their (disjoint) union, so `f` is
> harmonic on `A`, vanishes on both frontier circles, and has `V`-side `{f > 0}` at each,
> with `F = Log z` resp. `F = log 2 - Log z` giving `hchart` (`deriv F ≠ 0`).  Take `x = 0`,
> so `Z = {‖z‖ < 1}`, which is **not compact**, so the old hypothesis held.

The conclusion would supply `h : C(ℂ, ℂ)` fixing `{‖z‖ ≥ 1}` with `h '' Z ⊆ closure V`.
Restricted to the closed unit disk this is a map `D̄ → {1 ≤ ‖z‖ ≤ 2}` that is the identity
on `∂D̄`.  No such map exists: `∂D̄ ↪ closure V` generates `π₁(closure V) ≅ ℤ`, yet it would
factor through the contractible `D̄`.

The defect is that `¬ IsCompact Z` does not exclude a *relatively* compact end — a hole
rather than an end at infinity — and a hole cannot be collapsed onto its own boundary.
`not_isCompact_end` proves `¬ IsCompact Z` unconditionally, so it never had any content
here.

The correct hypothesis is on the component of `Vᶜ` (a **closed** set, so its components are
closed and "noncompact" genuinely means unbounded):

    hWnc : ¬ IsCompact (connectedComponentIn Vᶜ x)

which fails for the counterexample, where that component is the closed unit disk.  It is
exactly what `exists_level_piece_regular_frontier` already delivers and what
`exists_retraction_onto_closure` already receives — that hypothesis was being passed in and
then **ignored** (it was named `_hVnc`).  So no caller changes were needed.

A prover of this theorem will want `closure Z = connectedComponentIn Vᶜ x`, which turns
`hWnc` into `¬ IsCompact (closure Z)`.  That equality is a clopen argument in the
`Vᶜ`-component, and the open half of it is exactly `halfdisk_image_subset_end`
(`Fill/BoundaryEntry.lean`): near a frontier point the closed half-disk `{re ≤ c}` is the
closure of the open half-disk `{re < c}`, and the latter lies in `Z`.

## Proof

`exists_end_collapse_of_rayCollar` reduces the theorem to a `RayCollar` for every periodic
parametrisation of `frontier Z`, and `nonempty_rayCollar_of_end` (above) supplies it.  The
layers are:

* `Uniformization/Surface/Fill/PolyRay.lean` — `nonempty_simpleRayData` supplies the
  embedded, proper, shell-separated cutting ray (this was W7-P1/P2/P3, closed), and
  `Fill/ProperRay.lean`'s `nonempty_properRayData` strengthens it to escape every compact
  of `X` (item 1 below);
* `RayBuild.lean` — `nonempty_rayCollar_of_tubeData` turns raw tube coordinates into
  a `RayCollar`, discharging all collar-coordinate bookkeeping;
* `RayCollar.lean` — `exists_end_collapse_of_rayCollar` turns a `RayCollar` for the
  end into exactly this theorem.

The last layer is a `TubeData X Z CZ γ (γ 0)`, built in `Fill/TubeChain.lean`,
`Fill/TubeBuild.lean` and `nonempty_rayCollar_of_end` (design: `TubeDataDesign.md`): a two-sided
tubular neighbourhood of the cutting ray, i.e. closed half-collars `Sm`, `Sp`
sharing the ray edge `R`, with transverse/longitudinal coordinates `sm, tm`
(resp. `sp, tp`), matching `γ` on the circle edge (`hCZm`, `hCZp`) and covering
the circle apart from the far arc (`hCZcover`).

**Shape of that construction.**  The ray is a *chart polyline*: each segment is
straight in a chart.  Each segment gets an open rectangle in its own chart, stopping short
of the junctions, and each junction `q n` gets a disk in the chart of segment `n`.  In that
chart the next segment is a *curved* analytic arc (it can even be tangent to segment `n`), so
the junction disk carries a polar side function (`polar_side`) instead of a half-plane.  The
pieces are separated by the half-gap trick (`exists_halfGap_open`) using local finiteness
of the segments; `SimpleRayData.hshell` is not needed.

*Side consistency does not come for free.*  The normal `i · (b - a)` is preserved by the
orientation-preserving transition maps only to first order, which does not make
fixed-width rectangles glue: a rectangle reaching a junction contains points of the next
segment, and the two segments can meet in a cusp.  Instead each piece's raw side function is
multiplied by a sign `±1` chosen along the chain (`exists_chain_flips`): on each consecutive
overlap the two raw side functions agree or anti-agree (`sign_dichotomy`, using that both
halves of the overlap are convex in one chart and that the polar side function takes both
signs there), and the flip absorbs the anti-agreement.  No orientation argument is used.

*The coordinates are not the hard part either.*  `TubeData` constrains `sm, tm`
(resp. `sp, tp`) only by: continuity on the half-collar, range (`sm ∈ [0,1]`,
`tm ≥ 0`), vanishing on the ray edge (`hsm_R`), and the circle-edge relations
`hCZm`/`hCZp`.  Their behaviour in between is unconstrained, so they need not be
faithful transverse/longitudinal coordinates.  The prescription

* `sm = 0` on `R`, `sm = θ/ε` on `Sm ∩ CZ` (where `γ θ = x`),
* `tm = 0` on `Sm ∩ CZ`, `tm` arbitrary `≥ 0` elsewhere,

is continuous on the closed set `R ∪ (Sm ∩ CZ)` — the two pieces meet only at
`p = γ 0`, where both give `0` — so **Tietze** extends it to `Sm`.  `X` is normal
(metrizable, as `RayCollar.lean` already uses), so this is available.

**So the real content of gap #2 is the SETS.**  Construct closed `R, Sm, Sp` with
`R ⊆ Sm ∩ Sp`, `R \ {p} ⊆ Z`, `Sm ∪ Sp ⊆ Z ∪ CZ`, `Sm ∩ Sp ⊆ R`, circle traces
`Sm ∩ CZ = γ '' [0,ε]` and `Sp ∩ CZ = γ '' [1-ε,1]`, and the covering conditions
`hCZcover`, `hcov`, `hcovp`.  Given those, the coordinates follow by Tietze and the
`RayCollar`/collapse layers finish the job.

The delicate point is the circle-edge termination: arranging the half-collars to
meet `CZ` in exactly those two arcs.

**Interface mismatch — the entry segment is now built.**  `nonempty_simpleRayData` produces
a ray starting at a point `z₀ ∈ Z` — the *open* end — whereas `TubeData` needs the ray edge
`R` to satisfy `p ∈ R` and `R \ {p} ⊆ Z` with `p = γ 0` on the frontier circle `CZ`.  The
half of this that enters `Z` through `p` is discharged in `Fill/BoundaryEntry.lean`:

* `exists_halfdisk_chart` puts the frontier into the half-plane normal form at `p`.  The
  lever is `exists_biholo_chart_germ` (`Surface/LevelChart.lean`): promoting `F ∘ e` to a
  maximal-atlas chart `ψ` gives a coordinate whose **real part is `f` itself**, so the
  collar dichotomy `V = {f > c}` reads off as `closure V = {Re ≥ c}` on a disk about `p`.
* `exists_boundary_entry_segment` then produces a *chart-straight* segment from `ψ p` — the
  leftward radius `[ψ p, ψ p − r/2]` — whose punctured image lies in `Z`.  It lands in `Z`
  specifically (not some other component of `(closure V)ᶜ`) because the open half-disk is
  convex, hence connected, and meets `Z` since `p ∈ closure Z`.

Being chart-straight, the entry segment has the same shape as a `PLSeg`, so it can be
prepended to the polyline ray rather than glued as a foreign arc.

`exists_local_collar_of_halfdisk` goes one step further and builds, *inside the model
disk*, the ray edge (the leftward radius) together with the two quarter-disk half-collars,
discharging the set-level `TubeData` fields `hpR`, `hRSm`, `hRSp`, `hRZ`, `hSmZ`, `hSpZ`,
`hSmSp` and `hcovp` near `p`.  `halfdisk_end_eq` is what makes the circle-edge bookkeeping
tractable: near `p` the frontier circle is a straight diameter, so cutting it at `p` into
the two arcs is cutting the diameter into halves.

**Source check (2026-08-08): the half-collars are this repository's device, not the
paper's.**  Anghel–Stan (arXiv:2008.12189, Thm 12) do not build a two-sided collar at all.
They write: *"We cut `Z` along `δ` to obtain a topological surface `Z̃` with connected
boundary `∂Z̃ = δ′ ∪ [p′,p″] ∪ δ″`"*, define `μ : ∂Z̃ → [0,1]` to be `0` on `δ′`, `γ⁻¹`
along the original boundary arc and `1` on `δ″`, Tietze-extend it to `μ̃ : Z̃ → [0,1]`, and
compose with `γ`.  A tubular neighbourhood appears only in the *earlier* argument that
`∂Z` is connected, not in the retraction.

So `RayCollar`'s `Sm`/`Sp` with their `dm`/`dp` coordinates, and `TubeData`'s
`sm, tm, sp, tp`, half-widths and corner matching, exist to *simulate* the cut surface `Z̃`
without constructing it — Lean has no cheap "cut along an arc" operation, and forming `Z̃`
as a quotient and proving it is a surface with boundary is its own project.  The trade is
deliberate and `collapse_of_rayCollar` is already proved, so the device works; but it means
the collar's requirements are ours to choose, not constraints handed down by the source.

Two consequences.  First, when a collar field looks awkward, check whether the paper needs
anything like it before treating it as fixed — `hRcl` was checked this way and does turn out
to be needed (see `SimpleRayData` in `Fill/PolyRay.lean`), but that was not obvious in
advance.  Second, the "circle-edge termination in exactly two `ε`-arcs" below is *entirely*
an artefact of the collar encoding: in the paper the two arcs are just the two sides `δ′`,
`δ″` of the cut, and there is no `ε`.

**History of the gap.**  All three items are done.

1. *(Done.)* **`SimpleRayData` was not strong enough as stated.**  Its escape clause `hesc`
   is escape from the compacts *of `Z`*, but `TubeData.hRcl : IsClosed R` needs `R` closed
   *in `X`*: a ray running into the boundary circle leaves every compact subset of `Z` yet
   accumulates on `frontier Z` in `X`.  `nonempty_properRayData` (`Fill/ProperRay.lean`)
   now supplies `ProperRayData Z z₀ extends SimpleRayData Z z₀` with
   `hescX : ∀ K : Set X, IsCompact K → ∃ N, ∀ n ≥ N, Disjoint (segment n) K`.  Its inputs
   from this theorem's hypotheses are `hVcl` and
   `not_isCompact_closure_end hVo hfc hchart hdich hx hWnc`.  (Built by running the
   component recursion in the ambient `X`, against an exhaustion with `closure V ⊆ L 0`.)
2. *(Done.)* **Joining** the entry segment to the escaping ray.  No re-seeding of the
   `PolyRay.lean` recursion was needed: the join is done after the fact by *last exit*.
   `nonempty_anchoredRayData` (`Fill/AnchoredRay.lean`, from `hVo hVcl hfc hchart hdich hx
   hWnc` and any `p ∈ frontier Z`) starts a `ProperRayData` at `z₀ = ψ.symm (ψ p − r/2)` on
   the entry radius `S`; by `hescX` only finitely many segments meet `S`, so take the last
   segment `m` and the last parameter on it landing in `S`.  The hit point is
   `ψ.symm (ψ p − σ)` with `0 < σ ≤ r/2` (it is not `p`, as the ray lies in `Z`).  The new
   ray is `[ψ p, ψ p − σ]`, then the rest of segment `m`, then segments `m+1, m+2, …`;
   nothing after the hit returns to `S`, so it is simple, and it stays proper and
   shell-separated.  The result, `AnchoredRayData V x p`, keeps the half-disk chart as data
   and adds a clean disk `ψ.symm '' closedBall (ψ p) ρ` meeting no segment `n ≥ 1`; its ray
   `R` is closed (`isClosed_ray`), contains `p` (`mem_ray`), satisfies `R \ {p} ⊆ Z`
   (`ray_diff_subset`), and its segment family is locally finite (`locallyFinite_seg`).
3. *(Done.)* The half-collars `Sm`, `Sp` along the *global* ray and the circle-edge
   termination.  `exists_side_partition` (`Fill/TubeBuild.lean`) gives an open side
   partition `A ⊔ B` of a neighbourhood of the ray minus the ray; `Sm := R ∪ closure (A ∩ N)`
   and `Sp := R ∪ closure (B ∩ N)` (`tubeSetsOfSides`, `Fill/TubeSets.lean`).  At `p` no
   matching of `γ` with a chart coordinate is needed: `γ` runs monotonically along the line
   `re = c` of the half-disk chart (`exists_gamma_vertical`), and the corner box
   (`corner_facts`, `Fill/TubeCorner.lean`) meets the circle exactly in `γ '' [-ε, ε]`.  The
   coordinates `sm, sp` come from Tietze (`nonempty_tubeData_of_tubeSets`). -/
theorem exists_end_collapse_of_circleLiftsClose [T2Space X] [ConnectedSpace X]
    (hX : CircleLiftsClose X) {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V) (hVcl : IsCompact (closure V))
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
  exists_end_collapse_of_rayCollar_of_circleLiftsClose hX hVo hVconn hVcl hAo hfrA hharm hfc
    hchart hdich hx (nonempty_rayCollar_of_end hVo hVcl hfc hchart hdich hx hWnc)

/-- **The end-collapse retraction onto `closure V`.**  On a noncompact simply
connected surface, a relatively compact open connected `V` with exterior-disk
regular frontier and no compact complement component admits a continuous
retraction `r : X → X` of the whole surface onto `closure V`: `r` fixes
`closure V` pointwise and maps every point into `closure V`.

This is the Anghel–Stan retraction (W7 steps L5.5–L8): collapse each complement
end onto its frontier circle (`exists_end_collapse`), then compose the finitely
many collapses (`finite_ends`, `compList_collapse`). -/
theorem exists_retraction_onto_closure_of_circleLiftsClose [T2Space X] [ConnectedSpace X]
    (hX : CircleLiftsClose X) {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V)
    (hVcl : IsCompact (closure V))
    (hVnc : ∀ x ∉ V, ¬ IsCompact (connectedComponentIn Vᶜ x))
    {f : X → ℝ} {c : ℝ} {A : Set X} (hAo : IsOpen A) (hfrA : frontier V ⊆ A)
    (hharm : SurfaceHarmonicOn f A)
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x)) :
    ∃ r : C(X, X), (∀ x, r x ∈ closure V) ∧ (∀ a ∈ closure V, r a = a) := by
  classical
  set Ends := {Z : Set X | ∃ x, x ∈ (closure V)ᶜ ∧ Z = connectedComponentIn (closure V)ᶜ x}
    with hEnds
  have hEfin : Ends.Finite := finite_ends hVo hVcl hVconn.nonempty hdich hfc hchart
  -- Choose a collapse map for every end.
  have hcollapse : ∀ Z ∈ Ends, ∃ h : C(X, X),
      (∀ y ∉ Z, h y = y) ∧ (∀ y ∈ Z, h y ∈ closure V) := by
    rintro Z ⟨z, hz, rfl⟩
    have hzV : z ∉ V := fun hzV => hz (subset_closure hzV)
    exact exists_end_collapse_of_circleLiftsClose hX hVo hVconn hVcl hAo hfrA hharm hfc hchart
      hdich hz (hVnc z hzV)
  set H : Set X → C(X, X) :=
    fun Z => if hZ : Z ∈ Ends then (hcollapse Z hZ).choose else ContinuousMap.id X with hHdef
  have hHid : ∀ Z ∈ Ends, ∀ y ∉ Z, H Z y = y := by
    intro Z hZ y hy
    simp only [hHdef, dite_eq_left hZ]
    exact (hcollapse Z hZ).choose_spec.1 y hy
  have hHmap : ∀ Z ∈ Ends, ∀ y ∈ Z, H Z y ∈ closure V := by
    intro Z hZ y hy
    simp only [hHdef, dite_eq_left hZ]
    exact (hcollapse Z hZ).choose_spec.2 y hy
  -- The list of (collapse, end) pairs.
  set l : List (C(X, X) × Set X) := hEfin.toFinset.toList.map (fun Z => (H Z, Z)) with hl
  -- Membership analysis for `l`.
  have hmemZ : ∀ Z ∈ Ends, (H Z, Z) ∈ l := by
    intro Z hZ
    rw [hl]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr (hEfin.mem_toFinset.mpr hZ))
  have hmemp : ∀ p ∈ l, ∃ Z ∈ Ends, p = (H Z, Z) := by
    intro p hp
    rw [hl] at hp
    obtain ⟨Z, hZlist, rfl⟩ := List.mem_map.mp hp
    exact ⟨Z, hEfin.mem_toFinset.mp (Finset.mem_toList.mp hZlist), rfl⟩
  -- Verify the composition hypotheses.
  have hid : ∀ p ∈ l, ∀ y ∉ p.2, p.1 y = y := by
    intro p hp y hy
    obtain ⟨Z, hZ, rfl⟩ := hmemp p hp
    exact hHid Z hZ y hy
  have hmap : ∀ p ∈ l, ∀ y ∈ p.2, p.1 y ∈ closure V := by
    intro p hp y hy
    obtain ⟨Z, hZ, rfl⟩ := hmemp p hp
    exact hHmap Z hZ y hy
  have hdisj : ∀ p ∈ l, Disjoint (closure V) p.2 := by
    intro p hp
    obtain ⟨Z, ⟨z, hz, rfl⟩, rfl⟩ := hmemp p hp
    exact Set.disjoint_left.mpr (fun a ha haZ => (connectedComponentIn_subset _ _ haZ) ha)
  obtain ⟨hfix, hinto⟩ := compList_collapse l hid hmap hdisj
  refine ⟨compList l, fun y => ?_, hfix⟩
  by_cases hy : y ∈ closure V
  · exact hinto y (Or.inl hy)
  · -- `y` lies in its own end, which is one of the pieces of `l`.
    have hyc : y ∈ (closure V)ᶜ := hy
    set Zy := connectedComponentIn (closure V)ᶜ y with hZy
    have hZyEnds : Zy ∈ Ends := ⟨y, hyc, rfl⟩
    have hyZy : y ∈ Zy := mem_connectedComponentIn hyc
    exact hinto y (Or.inr ⟨(H Zy, Zy), hmemZ Zy hZyEnds, hyZy⟩)

/-- **The per-end collapse** on a simply connected surface: the special case
`CircleLiftsClose X` of `exists_end_collapse_of_circleLiftsClose`. -/
theorem exists_end_collapse [T2Space X] [ConnectedSpace X] [SimplyConnectedSpace X]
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
  exists_end_collapse_of_circleLiftsClose circleLiftsClose_of_simplyConnected hVo hVconn hVcl hAo
    hfrA hharm hfc hchart hdich hx hWnc

/-- **The end-collapse retraction onto `closure V`** on a noncompact simply connected surface:
the special case `CircleLiftsClose X` of `exists_retraction_onto_closure_of_circleLiftsClose`. -/
theorem exists_retraction_onto_closure [T2Space X] [ConnectedSpace X]
    [SimplyConnectedSpace X] {V : Set X} (hVo : IsOpen V) (hVconn : IsConnected V)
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
  exists_retraction_onto_closure_of_circleLiftsClose circleLiftsClose_of_simplyConnected hVo
    hVconn hVcl hVnc hAo hfrA hharm hfc hchart hdich

end Uniformization

end

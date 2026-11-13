/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.RayBuild

@[expose] public section

/-!
# Tube sets: the set-level content of `TubeData` (design lemmas L0, L1)

`TubeData` (`Fill/RayBuild.lean`) carries, besides the sets `R, Sm, Sp`, four coordinate
functions `sm, tm, sp, tp`.  These are vacuous: `tm = tp = 0`, and `sm, sp` are produced from
the sets by Tietze.  This file isolates the genuine content.

* `TubeSets` — the set-level fields of `TubeData`, plus the two circle-edge containments
  `Sm ∩ CZ ⊆ γ '' Icc 0 ε` and `Sp ∩ CZ ⊆ γ '' Icc (1 - ε) 1`.
* **L0** `nonempty_tubeData_of_tubeSets` — a `TubeSets` yields a `TubeData`.  The coordinate
  `sm` is a Tietze extension of the data `0` on `R` and `t / ε` at `γ t` (`t ∈ [0, ε]`);
  `sp` likewise with `γ (1 - t)`.  The helper `exists_edge_coord` does this once.
* **L1** `tubeSetsOfSides` — chart-free assembly of a `TubeSets` from a *side partition*:
  open disjoint `A, B ⊆ Z` and a closed `N`, with `Sm := R ∪ closure (A ∩ N)` and
  `Sp := R ∪ closure (B ∩ N)`.
* `nonempty_tubeData_of_sides`, `nonempty_tubeData_of_sides_W` — L1 and L0 combined, the
  second in the design's `A ∪ B = W \ R` form.

## Deviations from `TubeDataDesign.md`

* L0 assumes `[T2Space X] [NormalSpace X]` and `Disjoint Z CZ`, `range γ ⊆ CZ` instead of
  `MetrizableSpace X`, `IsOpen Z`, `CZ = frontier Z`, `range γ = CZ`.  (A metrizable space is
  normal; an open `Z` is disjoint from `frontier Z`.)
* L1 is stated without `W`.  The hypotheses `hWo`, `hRW` were never used.  The covering
  hypothesis is `N ⊆ A ∪ B ∪ R ∪ (Γm ∪ Γp)`, with `A, B ⊆ Z` given directly.  The `W` form
  is `nonempty_tubeData_of_sides_W`.
* L1 does not need injectivity of `γ`, nor `IsOpen Z`.  The arcs are written out as
  `γ '' Icc 0 ε` and `γ '' Icc (1 - ε) 1`, with no `Γm`/`Γp` equations.
* L1 is a `def`, so `Sm`, `Sp`, `R` and `ε` of the result unfold definitionally.
-/

open Set Topology Filter Function

namespace Uniformization

/-- **Set-level tube datum.**  Exactly the set fields of `TubeData`, with the coordinate
fields `sm, tm, sp, tp` and their edge relations replaced by the two circle-edge
containments `hSmCZ`, `hSpCZ`.  `nonempty_tubeData_of_tubeSets` recovers a `TubeData`. -/
structure TubeSets (X : Type*) [TopologicalSpace X] (Z CZ : Set X) (γ : ℝ → X) (p : X) where
  /-- Shared ray edge of the two half-collars. -/
  R : Set X
  /-- Minus half-collar. -/
  Sm : Set X
  /-- Plus half-collar. -/
  Sp : Set X
  /-- Half-width of the two circle arcs cut out by the collars. -/
  ε : ℝ
  hε : 0 < ε
  hε1 : ε < 1
  hRcl : IsClosed R
  hSmcl : IsClosed Sm
  hSpcl : IsClosed Sp
  hpR : p ∈ R
  hRSm : R ⊆ Sm
  hRSp : R ⊆ Sp
  hRZ : R \ {p} ⊆ Z
  hSmZ : Sm ⊆ Z ∪ CZ
  hSpZ : Sp ⊆ Z ∪ CZ
  hSmSp : Sm ∩ Sp ⊆ R
  hSmCZ : Sm ∩ CZ ⊆ γ '' Icc 0 ε
  hSpCZ : Sp ∩ CZ ⊆ γ '' Icc (1 - ε) 1
  hCZcover : CZ ⊆ Sm ∪ Sp ∪ γ '' Icc ε (1 - ε)
  hcov : ∀ r ∈ R \ {p}, ∀ᶠ x in 𝓝 r, x ∈ Sm ∪ Sp
  hcovp : ∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ Sm ∪ Sp

section Helpers

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map injective on a compact interval has a continuous inverse on the image
of that interval. -/
theorem exists_continuousOn_inv_Icc [T2Space X] {γ : ℝ → X} (hγc : Continuous γ) {a b : ℝ}
    (hinj : InjOn γ (Icc a b)) :
    ∃ θ : X → ℝ, ContinuousOn θ (γ '' Icc a b) ∧ ∀ t ∈ Icc a b, θ (γ t) = t := by
  classical
  refine ⟨invFunOn γ (Icc a b), ?_, fun t ht => hinj.leftInvOn_invFunOn ht⟩
  let f : Icc a b → X := fun s => γ s
  have hfc : Continuous f := hγc.comp continuous_subtype_val
  have hfi : Injective f := fun s s' h => Subtype.ext (hinj s.2 s'.2 h)
  have hemb : IsClosedEmbedding f := hfc.isClosedEmbedding hfi
  let g : γ '' Icc a b → Icc a b := fun y => ⟨invFunOn γ (Icc a b) y, invFunOn_mem y.2⟩
  have hfg : f ∘ g = Subtype.val := by
    funext y; exact invFunOn_eq y.2
  have hg : Continuous g := hemb.isEmbedding.continuous_iff.mpr (by rw [hfg]; exact
    continuous_subtype_val)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hg

omit [TopologicalSpace X] in
/-- A `1`-periodic map injective on `[0, 1)` is injective on `(0, 1]`. -/
theorem injOn_Ioc_of_periodic {γ : ℝ → X} (hγp : Periodic γ 1)
    (hγi : InjOn γ (Ico (0 : ℝ) 1)) : InjOn γ (Ioc (0 : ℝ) 1) := by
  have hγ1 : γ 1 = γ 0 := by simpa using hγp 0
  -- the shift `1 ↦ 0`
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ico (0 : ℝ) 1, γ t' = γ t ∧ (t' = 0 ↔ t = 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · exact ⟨0, ⟨le_rfl, one_pos⟩, by rw [h, hγ1], by simp [h]⟩
    · exact ⟨t, ⟨ht.1.le, h⟩, rfl, by constructor <;> intro h' <;> linarith [ht.1]⟩
  intro s hs t ht hst
  obtain ⟨s', hs', hs'γ, hs'0⟩ := key s hs
  obtain ⟨t', ht', ht'γ, ht'0⟩ := key t ht
  have he : s' = t' := hγi hs' ht' (by rw [hs'γ, ht'γ, hst])
  by_cases h1 : s = 1
  · have : t' = 0 := by rw [← he]; exact hs'0.mpr h1
    rw [h1, ht'0.mp this]
  · have hs'eq : s' = s := by
      rcases eq_or_lt_of_le hs.2 with h | h
      · exact absurd h h1
      · -- `key` produced `s' = s` in this case; recompute
        have : γ s' = γ s := hs'γ
        exact hγi hs' ⟨hs.1.le, h⟩ this
    have ht1 : t ≠ 1 := fun h => h1 (hs'0.mp (by rw [he]; exact ht'0.mpr h))
    have ht'eq : t' = t := by
      rcases eq_or_lt_of_le ht.2 with h | h
      · exact absurd h ht1
      · exact hγi ht' ⟨ht.1.le, h⟩ ht'γ
    rw [← hs'eq, ← ht'eq, he]

/-- **One Tietze edge coordinate.**  For `γ` continuous and injective on `[0, ε]`, and a
closed `R` meeting the arc `γ '' [0, ε]` at most in `γ 0`, there is a continuous
`s : X → [0, 1]` with `s = 0` on `R` and `s (γ t) = t / ε` on the arc. -/
theorem exists_edge_coord [T2Space X] [NormalSpace X] {R : Set X} {γ : ℝ → X}
    (hγc : Continuous γ) {ε : ℝ} (hε : 0 < ε) (hinj : InjOn γ (Icc 0 ε))
    (hRcl : IsClosed R) (hRΓ : ∀ t ∈ Icc 0 ε, γ t ∈ R → t = 0) :
    ∃ s : X → ℝ, Continuous s ∧ (∀ x, s x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ R, s x = 0) ∧
      ∀ t ∈ Icc 0 ε, s (γ t) = t / ε := by
  classical
  obtain ⟨θ, hθc, hθγ⟩ := exists_continuousOn_inv_Icc hγc hinj
  set Γ : Set X := γ '' Icc 0 ε with hΓ
  have hΓcl : IsClosed Γ := (isCompact_Icc.image hγc).isClosed
  set f : X → ℝ := fun x => if x ∈ R then 0 else θ x / ε with hf
  have hfΓ : ∀ x ∈ Γ, f x = θ x / ε := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hR : γ t ∈ R
    · have := hRΓ t ht hR
      subst this
      simp [hf, hR, hθγ 0 ht]
    · simp [hf, hR]
  have hfR : ContinuousOn f R :=
    (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) R).congr
      (fun x hx => by simp [hf, hx])
  have hfΓc : ContinuousOn f Γ := (hθc.div_const ε).congr hfΓ
  have hfc : ContinuousOn f (R ∪ Γ) := hfR.union_of_isClosed hfΓc hRcl hΓcl
  have hvals : ∀ x : ↥(R ∪ Γ), (R ∪ Γ).domRestrict f x ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨x, hx⟩
    show f x ∈ _
    by_cases hR : x ∈ R
    · simp [hf, hR]
    · have hxΓ : x ∈ Γ := hx.resolve_left hR
      rw [hfΓ x hxΓ]
      obtain ⟨t, ht, rfl⟩ := hxΓ
      rw [hθγ t ht]
      exact ⟨div_nonneg ht.1 hε.le, (div_le_one hε).mpr ht.2⟩
  obtain ⟨g, hg01, hgf⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed
      (⟨(R ∪ Γ).domRestrict f, hfc.domRestrict⟩ : C(↥(R ∪ Γ), ℝ)) hvals ⟨0, le_rfl, zero_le_one⟩
      (hRcl.union hΓcl)
  have hgeq : ∀ x ∈ R ∪ Γ, g x = f x := by
    intro x hx
    exact DFunLike.congr_fun hgf ⟨x, hx⟩
  refine ⟨g, g.continuous, hg01, fun x hx => by rw [hgeq x (Or.inl hx)]; simp [hf, hx], ?_⟩
  intro t ht
  have hmem : γ t ∈ Γ := ⟨t, ht, rfl⟩
  rw [hgeq _ (Or.inr hmem), hfΓ _ hmem, hθγ t ht]

end Helpers

/-! ## L0: tube sets give tube data -/

/-- **L0.**  A `TubeSets` yields a `TubeData`: take `tm = tp = 0`, and let `sm`, `sp` be the
Tietze edge coordinates of `exists_edge_coord` for the arcs `γ '' [0, ε]` and
`γ '' [1 - ε, 1]` (the latter run backwards, `t ↦ γ (1 - t)`). -/
theorem nonempty_tubeData_of_tubeSets {X : Type*} [TopologicalSpace X] [T2Space X]
    [NormalSpace X] {Z CZ : Set X} {γ : ℝ → X} {p : X}
    (hZCZ : Disjoint Z CZ) (hγc : Continuous γ) (hγp : Periodic γ 1)
    (hγr : range γ ⊆ CZ) (hγi : InjOn γ (Ico (0 : ℝ) 1)) (hp : γ 0 = p)
    (ts : TubeSets X Z CZ γ p) : Nonempty (TubeData X Z CZ γ p) := by
  classical
  have hγ1 : γ 1 = p := by rw [← hp]; simpa using hγp 0
  have hε := ts.hε
  have hε1 := ts.hε1
  -- a point of `R` on the circle is `p`
  have hRCZ : ∀ x ∈ ts.R, x ∈ CZ → x = p := by
    intro x hxR hxCZ
    by_contra hne
    exact hZCZ.ne_of_mem (ts.hRZ ⟨hxR, hne⟩) hxCZ rfl
  -- the minus coordinate
  have hinjm : InjOn γ (Icc 0 ts.ε) :=
    hγi.mono fun t (ht : t ∈ Icc 0 ts.ε) =>
      show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1, lt_of_le_of_lt ht.2 hε1⟩
  obtain ⟨sm, hsmc, hsm01, hsmR, hsmγ⟩ := exists_edge_coord hγc hε hinjm ts.hRcl
    (by
      intro t ht htR
      have h := hRCZ _ htR (hγr ⟨t, rfl⟩)
      rw [← hp] at h
      exact hγi (show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1, lt_of_le_of_lt ht.2 hε1⟩)
        (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, one_pos⟩) h)
  -- the plus coordinate, along `t ↦ γ (1 - t)`
  have hinjp : InjOn (fun t => γ (1 - t)) (Icc 0 ts.ε) := by
    intro s hs t ht hst
    have h := injOn_Ioc_of_periodic hγp hγi
      (show 1 - s ∈ Ioc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (show 1 - t ∈ Ioc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩) hst
    linarith
  obtain ⟨sp, hspc, hsp01, hspR, hspγ⟩ :=
    exists_edge_coord (γ := fun t => γ (1 - t)) (hγc.comp (by fun_prop)) hε hinjp ts.hRcl
    (by
      intro t ht htR
      have h := hRCZ _ htR (hγr ⟨_, rfl⟩)
      rw [← hγ1] at h
      have := injOn_Ioc_of_periodic hγp hγi
        (show 1 - t ∈ Ioc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩) h
      linarith)
  refine ⟨{
    R := ts.R
    Sm := ts.Sm
    Sp := ts.Sp
    sm := sm
    tm := fun _ => 0
    sp := sp
    tp := fun _ => 0
    ε := ts.ε
    hε := hε
    hε1 := hε1
    hRcl := ts.hRcl
    hSmcl := ts.hSmcl
    hSpcl := ts.hSpcl
    hpR := ts.hpR
    hRSm := ts.hRSm
    hRSp := ts.hRSp
    hRZ := ts.hRZ
    hSmZ := ts.hSmZ
    hSpZ := ts.hSpZ
    hSmSp := ts.hSmSp
    hsm_cont := hsmc.continuousOn
    htm_cont := continuousOn_const
    hsp_cont := hspc.continuousOn
    htp_cont := continuousOn_const
    hsm_mem := fun x _ => hsm01 x
    htm_nonneg := fun _ _ => le_rfl
    hsp_mem := fun x _ => hsp01 x
    htp_nonneg := fun _ _ => le_rfl
    hsm_R := hsmR
    hsp_R := hspR
    hCZm := ?_
    hCZp := ?_
    hCZcover := ts.hCZcover
    hcov := ts.hcov
    hcovp := ts.hcovp }⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := ts.hSmCZ hx
    refine ⟨rfl, ?_⟩
    rw [hsmγ t ht, mul_div_cancel₀ _ hε.ne']
  · intro x hx
    obtain ⟨τ, hτ, rfl⟩ := ts.hSpCZ hx
    refine ⟨rfl, ?_⟩
    have hmem : 1 - τ ∈ Icc 0 ts.ε := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have h := hspγ (1 - τ) hmem
    simp only [sub_sub_cancel] at h
    rw [h, mul_div_cancel₀ _ hε.ne', sub_sub_cancel]

/-! ## L1: tube sets from a side partition -/

section Sides

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {Z CZ R A B N : Set X} {γ : ℝ → X} {p : X} {ε : ℝ}

/-- **L1 (chart-free assembly).**  Given the ray edge `R` (closed, `R \ {p} ⊆ Z`), a *side
partition* by open disjoint `A, B ⊆ Z`, and a closed `N` covered by
`A ∪ B ∪ R ∪ (Γm ∪ Γp)` (`Γm := γ '' [0, ε]`, `Γp := γ '' [1 - ε, 1]`) which is a
neighbourhood of every ray point `r ≠ p` and contains the `Z`-points near `p`, the sets

* `Sm := R ∪ closure (A ∩ N)`,  `Sp := R ∪ closure (B ∩ N)`

form a `TubeSets`, provided the closures meet the circle arcs correctly: the `A`-side
closure meets `Γp` at most in `p`, and contains `Γm \ {p}` (and symmetrically for `B`). -/
def tubeSetsOfSides (hZCZ : Disjoint Z CZ) (hγc : Continuous γ) (hγp : Periodic γ 1)
    (hγr : range γ = CZ) (hp : γ 0 = p) (hε : 0 < ε) (hε1 : ε < 1)
    (hRcl : IsClosed R) (hpR : p ∈ R) (hRZ : R \ {p} ⊆ Z)
    (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z)
    (hNcl : IsClosed N) (hNsub : N ⊆ A ∪ B ∪ R ∪ (γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1))
    (hNnhds : ∀ r ∈ R \ {p}, N ∈ 𝓝 r) (hNp : ∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ N)
    (hAΓ : closure (A ∩ N) ∩ γ '' Icc (1 - ε) 1 ⊆ {p})
    (hBΓ : closure (B ∩ N) ∩ γ '' Icc 0 ε ⊆ {p})
    (hΓmA : γ '' Icc 0 ε \ {p} ⊆ closure (A ∩ N))
    (hΓpB : γ '' Icc (1 - ε) 1 \ {p} ⊆ closure (B ∩ N)) :
    TubeSets X Z CZ γ p :=
  have hγ1 : γ 1 = p := by rw [← hp]; simpa using hγp 0
  have hpm : p ∈ γ '' Icc 0 ε := ⟨0, ⟨le_rfl, hε.le⟩, hp⟩
  have hpp : p ∈ γ '' Icc (1 - ε) 1 := ⟨1, ⟨by linarith, le_rfl⟩, hγ1⟩
  have hΓCZ : γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1 ⊆ CZ := by
    rw [← hγr]; rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> exact ⟨t, rfl⟩
  have hΓcl : IsClosed (γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1) :=
    (isCompact_Icc.image hγc).isClosed.union (isCompact_Icc.image hγc).isClosed
  have hclA : closure (A ∩ N) ⊆ N := closure_minimal inter_subset_right hNcl
  have hclB : closure (B ∩ N) ⊆ N := closure_minimal inter_subset_right hNcl
  have hZnCZ : ∀ x ∈ Z, x ∉ CZ := fun x hx hx' => hZCZ.ne_of_mem hx hx' rfl
  have hRCZ : ∀ x ∈ R, x ∈ CZ → x = p := fun x hxR hxCZ => by
    by_contra hne; exact hZnCZ x (hRZ ⟨hxR, hne⟩) hxCZ
  have hRZCZ : R ⊆ Z ∪ CZ := fun x hx => by
    by_cases hxp : x = p
    · exact Or.inr (hΓCZ (Or.inl (hxp ▸ hpm)))
    · exact Or.inl (hRZ ⟨hx, hxp⟩)
  have hNZCZ : N ⊆ Z ∪ CZ := fun x hx => by
    rcases hNsub hx with ((hA | hB) | hR) | hΓ
    · exact Or.inl (hAZ hA)
    · exact Or.inl (hBZ hB)
    · exact hRZCZ hR
    · exact Or.inr (hΓCZ hΓ)
  -- a `Z`-point of `N` is in `A`, `B` or `R`
  have hNZ : ∀ x ∈ N, x ∉ γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1 → x ∈ A ∨ x ∈ B ∨ x ∈ R :=
    fun x hx hxΓ => by
      rcases hNsub hx with ((hA | hB) | hR) | hΓ
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr hR)
      · exact absurd hΓ hxΓ
  have hcovN : ∀ x ∈ N, x ∉ γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1 →
      x ∈ (R ∪ closure (A ∩ N)) ∪ (R ∪ closure (B ∩ N)) := fun x hx hxΓ => by
    rcases hNZ x hx hxΓ with hA | hB | hR
    · exact Or.inl (Or.inr (subset_closure ⟨hA, hx⟩))
    · exact Or.inr (Or.inr (subset_closure ⟨hB, hx⟩))
    · exact Or.inl (Or.inl hR)
  { R := R
    Sm := R ∪ closure (A ∩ N)
    Sp := R ∪ closure (B ∩ N)
    ε := ε
    hε := hε
    hε1 := hε1
    hRcl := hRcl
    hSmcl := hRcl.union isClosed_closure
    hSpcl := hRcl.union isClosed_closure
    hpR := hpR
    hRSm := subset_union_left
    hRSp := subset_union_left
    hRZ := hRZ
    hSmZ := union_subset hRZCZ (hclA.trans hNZCZ)
    hSpZ := union_subset hRZCZ (hclB.trans hNZCZ)
    hSmSp := by
      rintro x ⟨hxm | hxm, hxp | hxp⟩
      · exact hxm
      · exact hxm
      · exact hxp
      · by_contra hxR
        rcases hNsub (hclA hxm) with ((hA | hB) | hR) | hΓ
        · exact (hAB.mono_right inter_subset_left).closure_right hAo |>.ne_of_mem hA hxp rfl
        · exact (hAB.symm.mono_right inter_subset_left).closure_right hBo
            |>.ne_of_mem hB hxm rfl
        · exact hxR hR
        · rcases hΓ with hm | hp'
          · exact hxR ((hBΓ ⟨hxp, hm⟩ : x = p) ▸ hpR)
          · exact hxR ((hAΓ ⟨hxm, hp'⟩ : x = p) ▸ hpR)
    hSmCZ := by
      rintro x ⟨hxR | hxA, hxCZ⟩
      · exact hRCZ x hxR hxCZ ▸ hpm
      · rcases hNsub (hclA hxA) with ((hA | hB) | hR) | hΓ
        · exact absurd hxCZ (hZnCZ x (hAZ hA))
        · exact absurd hxCZ (hZnCZ x (hBZ hB))
        · exact hRCZ x hR hxCZ ▸ hpm
        · rcases hΓ with hm | hp'
          · exact hm
          · exact (hAΓ ⟨hxA, hp'⟩ : x = p) ▸ hpm
    hSpCZ := by
      rintro x ⟨hxR | hxB, hxCZ⟩
      · exact hRCZ x hxR hxCZ ▸ hpp
      · rcases hNsub (hclB hxB) with ((hA | hB) | hR) | hΓ
        · exact absurd hxCZ (hZnCZ x (hAZ hA))
        · exact absurd hxCZ (hZnCZ x (hBZ hB))
        · exact hRCZ x hR hxCZ ▸ hpp
        · rcases hΓ with hm | hp'
          · exact (hBΓ ⟨hxB, hm⟩ : x = p) ▸ hpp
          · exact hp'
    hCZcover := by
      intro x hx
      rw [← hγr] at hx
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, ht, hts⟩ := hγp.exists_mem_Ico₀ one_pos s
      rw [hts]
      by_cases h1 : t ≤ ε
      · have hm : γ t ∈ γ '' Icc 0 ε := ⟨t, ⟨ht.1, h1⟩, rfl⟩
        by_cases htp : γ t = p
        · exact Or.inl (Or.inl (Or.inl (htp ▸ hpR)))
        · exact Or.inl (Or.inl (Or.inr (hΓmA ⟨hm, htp⟩)))
      · by_cases h2 : 1 - ε ≤ t
        · have hm : γ t ∈ γ '' Icc (1 - ε) 1 := ⟨t, ⟨h2, ht.2.le⟩, rfl⟩
          by_cases htp : γ t = p
          · exact Or.inl (Or.inr (Or.inl (htp ▸ hpR)))
          · exact Or.inl (Or.inr (Or.inr (hΓpB ⟨hm, htp⟩)))
        · exact Or.inr ⟨t, ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩, rfl⟩
    hcov := by
      intro r hr
      have hrΓ : r ∉ γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1 :=
        fun h => hZnCZ r (hRZ hr) (hΓCZ h)
      filter_upwards [hNnhds r hr, hΓcl.isOpen_compl.mem_nhds hrΓ] with x hxN hxΓ
      exact hcovN x hxN hxΓ
    hcovp := by
      filter_upwards [hNp] with x hxN hxZ
      exact hcovN x (hxN hxZ) fun h => hZnCZ x hxZ (hΓCZ h) }

/-- **L1 + L0.**  The side-partition data of `tubeSetsOfSides` yields a `TubeData`. -/
theorem nonempty_tubeData_of_sides [NormalSpace X] (hZCZ : Disjoint Z CZ)
    (hγc : Continuous γ) (hγp : Periodic γ 1) (hγr : range γ = CZ)
    (hγi : InjOn γ (Ico (0 : ℝ) 1)) (hp : γ 0 = p) (hε : 0 < ε) (hε1 : ε < 1)
    (hRcl : IsClosed R) (hpR : p ∈ R) (hRZ : R \ {p} ⊆ Z)
    (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z)
    (hNcl : IsClosed N) (hNsub : N ⊆ A ∪ B ∪ R ∪ (γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1))
    (hNnhds : ∀ r ∈ R \ {p}, N ∈ 𝓝 r) (hNp : ∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ N)
    (hAΓ : closure (A ∩ N) ∩ γ '' Icc (1 - ε) 1 ⊆ {p})
    (hBΓ : closure (B ∩ N) ∩ γ '' Icc 0 ε ⊆ {p})
    (hΓmA : γ '' Icc 0 ε \ {p} ⊆ closure (A ∩ N))
    (hΓpB : γ '' Icc (1 - ε) 1 \ {p} ⊆ closure (B ∩ N)) :
    Nonempty (TubeData X Z CZ γ p) :=
  nonempty_tubeData_of_tubeSets hZCZ hγc hγp hγr.subset hγi hp
    (tubeSetsOfSides hZCZ hγc hγp hγr hp hε hε1 hRcl hpR hRZ hAo hBo hAB hAZ hBZ hNcl hNsub
      hNnhds hNp hAΓ hBΓ hΓmA hΓpB)

/-- **L1 + L0, design form.**  As `nonempty_tubeData_of_sides`, with the side partition
given as `A ∪ B = W \ R` for some `W ⊆ Z`, and `N ⊆ W ∪ R ∪ Γm ∪ Γp`. -/
theorem nonempty_tubeData_of_sides_W [NormalSpace X] {W : Set X} (hZCZ : Disjoint Z CZ)
    (hγc : Continuous γ) (hγp : Periodic γ 1) (hγr : range γ = CZ)
    (hγi : InjOn γ (Ico (0 : ℝ) 1)) (hp : γ 0 = p) (hε : 0 < ε) (hε1 : ε < 1)
    (hRcl : IsClosed R) (hpR : p ∈ R) (hRZ : R \ {p} ⊆ Z) (hWZ : W ⊆ Z)
    (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B) (hABW : A ∪ B = W \ R)
    (hNcl : IsClosed N) (hNsub : N ⊆ W ∪ R ∪ (γ '' Icc 0 ε ∪ γ '' Icc (1 - ε) 1))
    (hNnhds : ∀ r ∈ R \ {p}, N ∈ 𝓝 r) (hNp : ∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ N)
    (hAΓ : closure (A ∩ N) ∩ γ '' Icc (1 - ε) 1 ⊆ {p})
    (hBΓ : closure (B ∩ N) ∩ γ '' Icc 0 ε ⊆ {p})
    (hΓmA : γ '' Icc 0 ε \ {p} ⊆ closure (A ∩ N))
    (hΓpB : γ '' Icc (1 - ε) 1 \ {p} ⊆ closure (B ∩ N)) :
    Nonempty (TubeData X Z CZ γ p) := by
  have hAW : A ⊆ W \ R := hABW ▸ subset_union_left
  have hBW : B ⊆ W \ R := hABW ▸ subset_union_right
  refine nonempty_tubeData_of_sides hZCZ hγc hγp hγr hγi hp hε hε1 hRcl hpR hRZ hAo hBo hAB
    (fun x hx => hWZ (hAW hx).1) (fun x hx => hWZ (hBW hx).1) hNcl ?_ hNnhds hNp hAΓ hBΓ
    hΓmA hΓpB
  intro x hx
  rcases hNsub hx with (hW | hR) | hΓ
  · by_cases hxR : x ∈ R
    · exact Or.inl (Or.inr hxR)
    · have : x ∈ A ∪ B := hABW ▸ ⟨hW, hxR⟩
      exact Or.inl (Or.inl this)
  · exact Or.inl (Or.inr hR)
  · exact Or.inr hΓ

end Sides

end Uniformization

/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.Ends
public import Uniformization.Surface.Fill.CircleParam
public import Uniformization.Surface.Fill.BoundaryEntry

@[expose] public section

/-!
# Collapse of the complement ends onto `closure V` (W7 steps L5.5–L8)

This file assembles the **retraction** `r : C(X, X)` of the ambient simply
connected surface onto `closure V`, the object that drives the final
simple-connectivity transfer in `Fill.lean`:

* `isSimplyConnected_of_retract` (`Fill/Retraction.lean`) turns the retraction
  into `IsSimplyConnected (closure V)`;
* `isSimplyConnected_of_closure` (`Fill/Push.lean`) pushes that across the
  inner collar to `IsSimplyConnected V`.

The mathematical content is the Anghel–Stan ray-cut Tietze collapse: each end
`Z` (a component of `(closure V)ᶜ`, of which there are finitely many by
`finite_ends`, and which must be an end at infinity rather than a hole — see the
counterexample in `exists_end_collapse`'s docstring) carries a continuous
**collapse** map `h_Z : X → X` fixing everything outside `Z` and mapping `Z`
into `closure V`.  Because distinct ends are disjoint and every `h_Z` fixes
`closure V`, the finitely many collapses **compose** (via `compList`) to a
single retraction — no simultaneous closed-cover pasting is needed.

This file holds the composition bookkeeping (`compList_collapse`) and the
noncompactness facts about ends (`not_isCompact_end`, `not_isCompact_closure_end`,
`not_isCompact_end_diff`).  The per-end collapse `exists_end_collapse` (escaping ray +
two-sided collar + Tietze extension of the angular coordinate) and the global assembly
`exists_retraction_onto_closure` live in `Fill/EndCollapse.lean`: the ray construction they
depend on (`Fill/AnchoredRay.lean`, `Fill/TubeChain.lean`, `Fill/TubeBuild.lean`) imports
this file.
-/

open Set Metric Topology

namespace Uniformization

open Rado

section Composition

variable {X : Type*} [TopologicalSpace X]

/-- **Composition of disjoint-support collapses.**  A list of continuous
self-maps, each fixing everything outside its associated set `p.2`, each mapping
`p.2` into a common target `T`, and each with `p.2` disjoint from `T`, composes
(head-first, via `compList`) to a map that fixes `T` pointwise and sends every
point of `T ∪ ⋃ p.2` into `T`. -/
theorem compList_collapse (l : List (C(X, X) × Set X)) {T : Set X}
    (hid : ∀ p ∈ l, ∀ x ∉ p.2, p.1 x = x)
    (hmap : ∀ p ∈ l, ∀ x ∈ p.2, p.1 x ∈ T)
    (hdisj : ∀ p ∈ l, Disjoint T p.2) :
    (∀ x ∈ T, compList l x = x) ∧
    (∀ x, (x ∈ T ∨ ∃ p ∈ l, x ∈ p.2) → compList l x ∈ T) := by
  induction l with
  | nil =>
    refine ⟨fun x _ => rfl, fun x hx => ?_⟩
    rcases hx with h | ⟨p, hp, _⟩
    · simpa using h
    · simp at hp
  | cons p l ih =>
    have hid' := fun q hq => hid q (List.mem_cons_of_mem _ hq)
    have hmap' := fun q hq => hmap q (List.mem_cons_of_mem _ hq)
    have hdisj' := fun q hq => hdisj q (List.mem_cons_of_mem _ hq)
    obtain ⟨ihA, ihB⟩ := ih hid' hmap' hdisj'
    have hpid : ∀ x ∉ p.2, p.1 x = x := hid p (List.mem_cons_self ..)
    have hpmap : ∀ x ∈ p.2, p.1 x ∈ T := hmap p (List.mem_cons_self ..)
    have hpdisj : Disjoint T p.2 := hdisj p (List.mem_cons_self ..)
    have hToff : ∀ x ∈ T, p.1 x = x := fun x hx =>
      hpid x (Set.disjoint_left.mp hpdisj hx)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [compList_cons, hToff x hx]; exact ihA x hx
    · rw [compList_cons]
      apply ihB
      rcases hx with hxT | ⟨q, hq, hxq⟩
      · left; rw [hToff x hxT]; exact hxT
      · rcases List.mem_cons.mp hq with rfl | hq'
        · left; exact hpmap x hxq
        · by_cases hxp : x ∈ p.2
          · left; exact hpmap x hxp
          · right; exact ⟨q, hq', by rw [hpid x hxp]; exact hxq⟩

end Composition

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **Every complement end is noncompact.**  A connected component `W` of the
open set `(closure V)ᶜ` is open; were it compact it would be clopen, hence
(by connectedness of `X`) all of `X`, forcing `closure V = ∅` and contradicting
`V.Nonempty`. -/
theorem not_isCompact_end [T2Space X] [ConnectedSpace X] {V : Set X}
    (hVne : V.Nonempty) {x : X} (hx : x ∈ (closure V)ᶜ) :
    ¬ IsCompact (connectedComponentIn (closure V)ᶜ x) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  intro hK
  set W := connectedComponentIn (closure V)ᶜ x with hW
  have hWopen : IsOpen W := isClosed_closure.isOpen_compl.connectedComponentIn
  have hWne : W.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hclopen : IsClopen W := ⟨hK.isClosed, hWopen⟩
  have hWuniv : W = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left hWne.ne_empty
  have hsub : W ⊆ (closure V)ᶜ := connectedComponentIn_subset _ _
  rw [hWuniv] at hsub
  have hcvempty : closure V = ∅ := by
    rw [← Set.compl_univ_iff]; exact Set.univ_subset_iff.mp hsub
  exact hVne.ne_empty (Set.subset_eq_empty subset_closure hcvempty)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **The closure of an end is the corresponding component of `Vᶜ`.**

`Z = connectedComponentIn (closure V)ᶜ x` is a component of an *open* set, so `Z` itself
says nothing about compactness at infinity; `W = connectedComponentIn Vᶜ x` is a component
of a *closed* set, so `¬ IsCompact W` genuinely means unbounded.  This identifies the two:
`closure Z = W`.

Consequently `exists_end_collapse`'s hypothesis `hWnc` is exactly `¬ IsCompact (closure Z)`,
which is the form a prover of that theorem wants (the ray edge `R` must be closed in `X`,
so the end has to reach infinity rather than merely fail to be compact).

The proof is a connectedness argument.  `closure Z ⊆ W` because `closure Z` is connected,
contains `x`, and avoids the open `V`.  For the reverse, every point of `closure Z` has an
open neighbourhood `N` with `N ∩ Vᶜ ⊆ closure Z`: interior points use `Z` itself, and a
frontier point `q ∈ frontier Z ⊆ frontier V` uses the half-disk model of
`exists_halfdisk_chart` at `q`, where `Vᶜ` is the closed half-disk `{re ≤ c}` and
`halfdisk_end_eq` identifies `{re < c}` with `Z` and `{re = c}` with `frontier Z` — so the
whole closed half-disk lies in `closure Z`.  The union `U` of these neighbourhoods and the
open set `(closure Z)ᶜ` then cover the preconnected `W`, and `U ∩ W ⊆ closure Z` forces the
second piece to be empty. -/
theorem closure_end_eq_component_compl [T2Space X] [ConnectedSpace X]
    {V : Set X} (hVo : IsOpen V) {f : X → ℝ} {c : ℝ}
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ) :
    closure (connectedComponentIn (closure V)ᶜ x) = connectedComponentIn Vᶜ x := by
  classical
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  obtain ⟨A', hA'o, hfrA', hpos, hneg, -⟩ := exists_collar_dichotomy hdich hfc
  set Z : Set X := connectedComponentIn (closure V)ᶜ x with hZdef
  set W : Set X := connectedComponentIn Vᶜ x with hWdef
  have hZo : IsOpen Z := isClosed_closure.isOpen_compl.connectedComponentIn
  have hxZ : x ∈ Z := mem_connectedComponentIn hx
  have hxVc : x ∈ Vᶜ := fun hxV => hx (subset_closure hxV)
  have hfrVc : frontier V ⊆ Vᶜ := fun ξ hξ => (hVo.frontier_eq ▸ hξ).2
  have hfrZ : frontier Z ⊆ frontier V := frontier_component_compl_closure_subset
  -- `closure Z = Z ∪ frontier Z`, and both sides sit in `Vᶜ`
  have hclZsplit : ∀ q ∈ closure Z, q ∈ Z ∨ q ∈ frontier Z := by
    intro q hq
    by_cases h : q ∈ Z
    · exact Or.inl h
    · exact Or.inr (by rw [hZo.frontier_eq]; exact ⟨hq, h⟩)
  have hclZVc : closure Z ⊆ Vᶜ := by
    intro q hq
    rcases hclZsplit q hq with h | h
    · exact fun hqV => (connectedComponentIn_subset _ _ h) (subset_closure hqV)
    · exact hfrVc (hfrZ h)
  have hclZW : closure Z ⊆ W :=
    (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure hxZ) hclZVc
  -- every point of `closure Z` has a neighbourhood meeting `Vᶜ` only inside `closure Z`
  have hlocal : ∀ q ∈ closure Z, ∃ N : Set X, IsOpen N ∧ q ∈ N ∧ N ∩ Vᶜ ⊆ closure Z := by
    intro q hq
    rcases hclZsplit q hq with hqZ | hqfr
    · exact ⟨Z, hZo, hqZ, fun y hy => subset_closure hy.1⟩
    · -- frontier point: use the half-disk model at `q`
      have hqfrV : q ∈ frontier V := hfrZ hqfr
      obtain ⟨e, he, hqe, F, hFan, hFre, hFd⟩ := hchart q hqfrV
      obtain ⟨ψ, hψ, r, hr, hqψ, hψpre, hbtgt, hbA', hclos⟩ :=
        exists_halfdisk_chart hA'o hpos (hfrA' hqfrV) (hfc q hqfrV) he hqe hFan hFre hFd
      obtain ⟨hZiff, hFiff⟩ := halfdisk_end_eq hr hqψ hbtgt hclos hqfr
      refine ⟨ψ.source ∩ ψ ⁻¹' ball (ψ q) r,
        ψ.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball,
        ⟨hqψ, mem_ball_self hr⟩, ?_⟩
      rintro y ⟨⟨hys, hyb⟩, hyV⟩
      simp only [mem_preimage] at hyb
      have hy' : ψ.symm (ψ y) = y := ψ.left_inv hys
      obtain ⟨hyA', hyf⟩ := hbA' (ψ y) hyb
      rw [hy'] at hyA' hyf
      have hyle : (ψ y).re ≤ c := by rw [← hyf]; exact (hneg y hyA').mp hyV
      rcases lt_or_eq_of_le hyle with hlt | heq
      · exact subset_closure (by have := (hZiff (ψ y) hyb).mpr hlt; rwa [hy'] at this)
      · exact frontier_subset_closure (by
          have := (hFiff (ψ y) hyb).mpr heq; rwa [hy'] at this)
  choose! N hNo hqN hNsub using hlocal
  set U : Set X := ⋃ q ∈ closure Z, N q with hUdef
  have hUo : IsOpen U := isOpen_biUnion fun q hq => hNo q hq
  have hclU : closure Z ⊆ U := fun q hq => mem_biUnion hq (hqN q hq)
  have hUVc : U ∩ Vᶜ ⊆ closure Z := by
    rintro y ⟨hyU, hyV⟩
    obtain ⟨q, hq, hyN⟩ := mem_iUnion₂.mp hyU
    exact hNsub q hq ⟨hyN, hyV⟩
  -- `W` is preconnected and covered by `U` and `(closure Z)ᶜ`; the second piece is empty
  refine Set.Subset.antisymm hclZW ?_
  by_contra hcon
  obtain ⟨w, hwW, hwn⟩ := Set.not_subset.mp hcon
  have hcover : W ⊆ U ∪ (closure Z)ᶜ := by
    intro v hv
    by_cases h : v ∈ closure Z
    · exact Or.inl (hclU h)
    · exact Or.inr h
  obtain ⟨y, hyW, hyU, hyn⟩ :=
    isPreconnected_connectedComponentIn U (closure Z)ᶜ hUo isClosed_closure.isOpen_compl
      hcover ⟨x, mem_connectedComponentIn hxVc, hclU (subset_closure hxZ)⟩ ⟨w, hwW, hwn⟩
  exact hyn (hUVc ⟨hyU, connectedComponentIn_subset _ _ hyW⟩)

omit [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **Building block for the adapted exhaustion.**  For `L` compact and `U` an open
neighbourhood of `frontier Z`, the slab `closure Z ∩ L \ U` is compact *and* contained in
`Z`.

(Historical: the strengthened escape clause was eventually proved without an exhaustion of
`Z` — `nonempty_properRayData`, `Fill/ProperRay.lean`, recurses in the ambient `X`.)

The strengthened escape clause needs a compact exhaustion of `Z` whose members are bounded
away from `frontier Z` — so that the complement components split into collar pieces inside
`U` and far pieces outside `L`, the first kind being excluded by
`inter_diff_nonempty_of_not_isCompact_closure`.  This supplies the members: take `L` from a
compact exhaustion of `X` and `U` from a neighbourhood basis of the compact `frontier Z`.

Containment in `Z` is the point worth noticing.  The slab is cut from `closure Z`, not from
`Z`, which is what makes it closed in `X` and hence compact; deleting `U ⊇ frontier Z` then
removes exactly `closure Z \ Z`, so nothing on the frontier survives.  Stated without a
metric, so no metrizability instance is needed. -/
theorem isCompact_slab_and_subset {Z L U : Set X} (hZo : IsOpen Z)
    (hL : IsCompact L) (hUo : IsOpen U) (hfrU : frontier Z ⊆ U) :
    IsCompact ((closure Z ∩ L) \ U) ∧ ((closure Z ∩ L) \ U) ⊆ Z := by
  constructor
  · -- closed ∩ compact
    have hre : (closure Z ∩ L) \ U = (closure Z ∩ Uᶜ) ∩ L := by
      ext y; constructor
      · rintro ⟨⟨hz, hl⟩, hu⟩; exact ⟨⟨hz, hu⟩, hl⟩
      · rintro ⟨⟨hz, hu⟩, hl⟩; exact ⟨⟨hz, hl⟩, hu⟩
    rw [hre]
    exact hL.inter_left (isClosed_closure.inter hUo.isClosed_compl)
  · -- deleting `U` removes exactly the frontier
    rintro y ⟨⟨hz, -⟩, hu⟩
    by_contra hyZ
    exact hu (hfrU (by rw [hZo.frontier_eq]; exact ⟨hz, hyZ⟩))

omit [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **The `X`-closure invariant forces a set out of the frontier collar.**  If `U` is a
relatively compact open set and `C ⊆ Z` has noncompact closure in `X`, then `C` must meet
`Z \ U`.

This was planned as the crux of the strengthened escape clause (see `SimpleRayData`'s
docstring in `Fill/PolyRay.lean`); the proved route, `Fill/ProperRay.lean`, does not use it.  With the exhaustion chosen so that the complement components of `Z`
split into *collar* pieces inside `U` and *far* pieces outside a compact of `X`, this lemma
says the collar pieces are exactly the ones the `X`-closure invariant excludes: anything
trapped in `U` has closure inside the compact `closure U`.  So a ray carrying that invariant
cannot accumulate on `frontier Z`, which is the failure mode the current `hesc` permits.

Note the contrast with the `Z`-closure invariant, which does *not* exclude them: a collar
piece has noncompact closure in `Z`, because its points approach `frontier Z` and so lie in
no compact subset of `Z`. -/
theorem inter_diff_nonempty_of_not_isCompact_closure {Z U C : Set X}
    (hUcl : IsCompact (closure U)) (hCZ : C ⊆ Z) (hC : ¬ IsCompact (closure C)) :
    (C ∩ (Z \ U)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hempty
  refine hC (hUcl.of_isClosed_subset isClosed_closure (closure_mono ?_))
  -- `C` misses `Z \ U` and sits in `Z`, so it sits in `U`
  intro y hy
  by_contra hyU
  exact absurd (Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, hCZ hy, hyU⟩) not_false

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **An end reaches infinity.**  Restatement of `exists_end_collapse`'s hypothesis `hWnc`
in the form its proof needs: the end has noncompact closure, so a cutting ray inside it can
escape every compact set of `X` and the ray edge `R` can be closed in `X`.

This is what fails for the hole in the counterexample recorded on `exists_end_collapse`:
there `closure Z` is the closed unit disk. -/
theorem not_isCompact_closure_end [T2Space X] [ConnectedSpace X]
    {V : Set X} (hVo : IsOpen V) {f : X → ℝ} {c : ℝ}
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ)
    (hWnc : ¬ IsCompact (connectedComponentIn Vᶜ x)) :
    ¬ IsCompact (closure (connectedComponentIn (closure V)ᶜ x)) := by
  rw [closure_end_eq_component_compl hVo hfc hchart hdich hx]
  exact hWnc

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **An end has unbounded part away from its frontier circle.**  If `U` is any relatively
compact open neighbourhood of `frontier Z`, then `Z \ U` is closed in `X` and still
noncompact.

This was planned as the geometric fact behind the *strengthened* escape clause (the proved
route, `nonempty_properRayData` in `Fill/ProperRay.lean`, uses `not_isCompact_closure_end`
instead).  `SimpleRayData.hesc`
only asks the ray to leave every compact subset of `Z`, which a ray running into the
frontier circle already does — so it does not force the ray edge `R` to be closed in `X`
(see the note on `exists_end_collapse`).  What is needed is a ray escaping every compact of
`X`, and this lemma says there is somewhere for such a ray to go: after deleting a collar
neighbourhood of the boundary circle, what remains is still unbounded, and it is closed, so
a compact exhaustion of it is an exhaustion by sets that stay away from `frontier Z`.

Closedness holds because `closure Z = Z ∪ frontier Z` and `frontier Z ⊆ U`, so
`closure (Z \ U) ⊆ closure Z ∩ Uᶜ = Z \ U`.  Noncompactness because otherwise
`closure Z ⊆ (Z \ U) ∪ closure U` would be compact, contradicting `hWnc` via
`closure_end_eq_component_compl`. -/
theorem not_isCompact_end_diff [T2Space X] [ConnectedSpace X]
    {V : Set X} (hVo : IsOpen V) {f : X → ℝ} {c : ℝ}
    (hfc : ∀ ξ ∈ frontier V, f ξ = c)
    (hchart : ∀ ξ ∈ frontier V, ∃ e ∈ riemannAtlas X, ξ ∈ e.source ∧
        ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e ξ) ∧
          (∀ᶠ z in 𝓝 (e ξ), (F z).re = f (e.symm z)) ∧ deriv F (e ξ) ≠ 0)
    (hdich : ∀ ξ ∈ frontier V, ∀ᶠ x in 𝓝 ξ, (x ∈ V ↔ c < f x))
    {x : X} (hx : x ∈ (closure V)ᶜ)
    (hWnc : ¬ IsCompact (connectedComponentIn Vᶜ x))
    {U : Set X} (hUo : IsOpen U)
    (hfrU : frontier (connectedComponentIn (closure V)ᶜ x) ⊆ U)
    (hUcl : IsCompact (closure U)) :
    IsClosed (connectedComponentIn (closure V)ᶜ x \ U) ∧
      ¬ IsCompact (connectedComponentIn (closure V)ᶜ x \ U) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  set Z : Set X := connectedComponentIn (closure V)ᶜ x with hZdef
  have hZo : IsOpen Z := isClosed_closure.isOpen_compl.connectedComponentIn
  have hnc : ¬ IsCompact (closure Z) :=
    not_isCompact_closure_end hVo hfc hchart hdich hx hWnc
  -- `closure Z ⊆ Z ∪ frontier Z`
  have hsplit : closure Z ⊆ Z ∪ frontier Z := by
    intro q hq
    by_cases h : q ∈ Z
    · exact Or.inl h
    · exact Or.inr (by rw [hZo.frontier_eq]; exact ⟨hq, h⟩)
  have hcl : IsClosed (Z \ U) := by
    rw [← closure_subset_iff_isClosed]
    intro q hq
    have hq' : q ∈ closure Z ∩ Uᶜ := by
      refine ⟨closure_mono (Set.sdiff_subset (t := U)) hq, ?_⟩
      have : closure (Z \ U) ⊆ closure Uᶜ := closure_mono (Set.sdiff_subset_compl _ _)
      simpa [hUo.isClosed_compl.closure_eq] using this hq
    rcases hsplit hq'.1 with h | h
    · exact ⟨h, hq'.2⟩
    · exact absurd (hfrU h) hq'.2
  refine ⟨hcl, fun hK => hnc ?_⟩
  -- `closure Z ⊆ (Z \ U) ∪ closure U`, a union of two compacts
  have hsub : closure Z ⊆ (Z \ U) ∪ closure U := by
    intro q hq
    by_cases hqU : q ∈ U
    · exact Or.inr (subset_closure hqU)
    · rcases hsplit hq with h | h
      · exact Or.inl ⟨h, hqU⟩
      · exact absurd (hfrU h) hqU
  exact (hK.union hUcl).of_isClosed_subset isClosed_closure hsub

end Uniformization

/-
Copyright (c) 2026 Rado Kirov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rado Kirov
-/

module

public import Uniformization.Surface.Fill.PolyRay

@[expose] public section

/-!
# The cutting ray is proper in the ambient surface

`nonempty_simpleRayData` (`Fill/PolyRay.lean`) builds the cutting ray of an end
`Z = connectedComponentIn (closure V)ᶜ x₀` by a component recursion *inside `↥Z`*, so it
only escapes the compacts **of `Z`** (`SimpleRayData.hesc`).  `TubeData.hRcl` needs the
ray closed **in `X`**, i.e. escape from every compact of `X`.  This file supplies that.

**Construction: run the recursion in the ambient `X`.**  Take a compact exhaustion `L` of
`X` with `closure V ⊆ L 0`.  Every connected component of `(L n)ᶜ` is a connected subset of
`(closure V)ᶜ`, so one through a point of `Z` lies inside `Z`.

* *Seed.*  `closure Z` is noncompact, so `exists_noncompact_subcomponent_of_set` (at `S := Z`,
  level `0`) gives `b ∈ Z \ L 0` whose component `C₀` of `(L 0)ᶜ` has noncompact closure;
  `C₀ ⊆ Z` by the observation above.
* *Refinement.*  The same lemma (at `S := Cₙ`, level `n + 1`) gives the nested chain
  `Cₙ₊₁ ⊆ Cₙ` of components of `(L n)ᶜ` of noncompact closure.
* *Stages.*  Stage `0` is `Z` itself (from `z₀` to `b`), stage `n + 1` is `Cₙ`.  These are
  handed to the pruning engine `simpleRayData_of_stages`, whose tail clause puts the ray
  eventually inside each `Cₙ ⊆ (L n)ᶜ`; a compact `K ⊆ X` lies in some `L N`, so the ray
  eventually avoids it.
-/

open Set Topology Filter

noncomputable section

namespace Uniformization

open Rado

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- **Simple ray data that is proper in the ambient space.**  `SimpleRayData` plus escape
from every compact subset of `X` (not just of `Z`): only finitely many segments meet a given
compact `K ⊆ X`.  This is what makes the ray closed in `X` (`TubeData.hRcl`). -/
structure ProperRayData (Z : Set X) (z₀ : X) extends SimpleRayData Z z₀ where
  /-- The family escapes every compact subset of the ambient `X`. -/
  hescX : ∀ K : Set X, IsCompact K →
      ∃ N : ℕ, ∀ n ≥ N, Disjoint ((e n).symm '' segment ℝ (a n) (b n)) K

/-- **The cutting ray of an end, proper in `X`.**  For `closure V` compact and an end
`Z = connectedComponentIn (closure V)ᶜ x₀` whose **closure** is noncompact, there is, from
any base point `z₀ ∈ Z`, a `ProperRayData`: simple shell-separated chart-polyline ray data in
`Z` escaping every compact subset of `X`.

The closure hypothesis is what `not_isCompact_closure_end` (`Fill/Collapse.lean`) supplies
from `exists_end_collapse`'s `hWnc`.  The recursion runs in the ambient `X`; see the module
docstring. -/
theorem nonempty_properRayData [T2Space X] [ConnectedSpace X] {V : Set X} {x₀ : X}
    (hVcl : IsCompact (closure V))
    (hZnc : ¬ IsCompact (closure (connectedComponentIn (closure V)ᶜ x₀)))
    {z₀ : X} (hz₀ : z₀ ∈ connectedComponentIn (closure V)ᶜ x₀) :
    Nonempty (ProperRayData (connectedComponentIn (closure V)ᶜ x₀) z₀) := by
  classical
  have : LocallyCompactSpace X := Rado.locallyCompactSpace
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  have : SecondCountableTopology X := Rado.secondCountableTopology_of_riemannSurface
  have : SigmaCompactSpace X := sigmaCompactSpace_of_locallyCompact_secondCountable
  set Z := connectedComponentIn (closure V)ᶜ x₀ with hZdef
  have hZopen : IsOpen Z := isClosed_closure.isOpen_compl.connectedComponentIn
  -- an exhaustion of `X` whose first member already contains `closure V`
  let K₀ : CompactExhaustion X := default
  obtain ⟨p, hp⟩ := K₀.exists_superset_of_isCompact hVcl
  let L : CompactExhaustion X :=
    { toFun := fun n => K₀ (n + p)
      isCompact' := fun n => K₀.isCompact (n + p)
      subset_interior_succ' := fun n => by
        show K₀ (n + p) ⊆ interior (K₀ (n + 1 + p))
        rw [show n + 1 + p = n + p + 1 by omega]
        exact K₀.subset_interior_succ (n + p)
      iUnion_eq' := by
        refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
        obtain ⟨n, hn⟩ := K₀.exists_mem x
        exact ⟨n, K₀.subset (Nat.le_add_right n p) hn⟩ }
  have hVL : ∀ n, closure V ⊆ L n := fun n =>
    hp.trans (K₀.subset (Nat.le_add_left p n))
  -- **Key observation**: a complement component of `L n` through a point of `Z` lies in `Z`.
  have hcompZ : ∀ n y, y ∈ Z → y ∉ L n → connectedComponentIn (L n)ᶜ y ⊆ Z := by
    intro n y hy hyL
    have hsub : connectedComponentIn (L n)ᶜ y ⊆ (closure V)ᶜ :=
      (connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.mpr (hVL n))
    show _ ⊆ connectedComponentIn (closure V)ᶜ x₀
    rw [connectedComponentIn_eq hy]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hyL) hsub
  -- **Seed**: a point of `Z \ L 0` whose `(L 0)ᶜ`-component has noncompact closure.
  obtain ⟨b, hbL, hbZ, hbnc⟩ := exists_noncompact_subcomponent_of_set L hZnc 0
  -- **Refinement step.**
  have hstep : ∀ (m : ℕ) (x : X), x ∉ L m →
      ¬ IsCompact (closure (connectedComponentIn (L m)ᶜ x)) →
      ∃ y, y ∉ L (m + 1) ∧ y ∈ connectedComponentIn (L m)ᶜ x ∧
        ¬ IsCompact (closure (connectedComponentIn (L (m + 1))ᶜ y)) :=
    fun m _ _ hx => exists_noncompact_subcomponent_of_set L hx (m + 1)
  choose! g hg1 hg2 hg3 using hstep
  -- the chain of escaping points
  let c : ℕ → X := fun m => Nat.rec (motive := fun _ => X) b (fun k x => g k x) m
  have hc0 : c 0 = b := rfl
  have hcsucc : ∀ m, c (m + 1) = g m (c m) := fun _ => rfl
  have hcP : ∀ m, c m ∉ L m ∧ ¬ IsCompact (closure (connectedComponentIn (L m)ᶜ (c m))) := by
    intro m
    induction m with
    | zero => exact ⟨hbL, hbnc⟩
    | succ m ih => rw [hcsucc]; exact ⟨hg1 m (c m) ih.1 ih.2, hg3 m (c m) ih.1 ih.2⟩
  -- the components
  set C : ℕ → Set X := fun m => connectedComponentIn (L m)ᶜ (c m) with hCdef
  have hCopen : ∀ m, IsOpen (C m) := fun m =>
    ((L.isCompact m).isClosed.isOpen_compl).connectedComponentIn
  have hcC : ∀ m, c m ∈ C m := fun m => mem_connectedComponentIn (hcP m).1
  have hCpre : ∀ m, IsPreconnected (C m) := fun _ => isPreconnected_connectedComponentIn
  have hCsub : ∀ m, C m ⊆ (L m)ᶜ := fun _ => connectedComponentIn_subset _ _
  have hC1 : ∀ m, c (m + 1) ∈ C m := fun m => by
    rw [hcsucc]; exact hg2 m (c m) (hcP m).1 (hcP m).2
  have hCdec : ∀ m, C (m + 1) ⊆ C m := fun m =>
    (connectedComponentIn_mono _ (Set.compl_subset_compl.mpr (L.subset m.le_succ))).trans
      (connectedComponentIn_eq (hC1 m)).symm.subset
  have hCZ : ∀ m, C m ⊆ Z := by
    intro m
    induction m with
    | zero => exact hcompZ 0 b hbZ hbL
    | succ m ih => exact (hCdec m).trans ih
  -- the stages: `Z` first (from `z₀` to `b`), then the chain `C`
  let Om : ℕ → Set X := fun n => Nat.rec (motive := fun _ => Set X) Z (fun m _ => C m) n
  let aa : ℕ → X := fun n => Nat.rec (motive := fun _ => X) z₀ (fun m _ => c m) n
  have hescape : ∀ S : Set X, IsCompact S → S ⊆ Z →
      ∃ N, ∀ n, N ≤ n → Disjoint S (Om n) := by
    intro S hS _
    obtain ⟨N, hN⟩ := L.exists_superset_of_isCompact hS
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Set.disjoint_left.mpr fun x hxS hxO => hCsub m hxO ?_
    exact L.subset (by omega) (hN hxS)
  obtain ⟨d, htail⟩ := simpleRayData_of_stages (Z := Z) (z₀ := z₀) hZopen aa rfl Om
    (fun n => by cases n with
      | zero => exact hZopen
      | succ m => exact hCopen m)
    (fun n => by cases n with
      | zero => exact isPreconnected_connectedComponentIn
      | succ m => exact hCpre m)
    (fun n => by cases n with
      | zero => exact subset_rfl
      | succ m => exact hCZ m)
    (fun n => by cases n with
      | zero => exact hz₀
      | succ m => exact hcC m)
    (fun n => by cases n with
      | zero => exact hbZ
      | succ m => exact hC1 m)
    (fun n => by cases n with
      | zero => exact hCZ 0
      | succ m => exact hCdec m)
    hescape
  refine ⟨{ toSimpleRayData := d, hescX := fun K hK => ?_ }⟩
  obtain ⟨N, hN⟩ := L.exists_superset_of_isCompact hK
  obtain ⟨M, hM⟩ := htail (N + 1)
  exact ⟨M, fun i hi => Set.disjoint_left.mpr fun x hx hxK => hCsub N (hM i hi hx) (hN hxK)⟩

end Uniformization

end

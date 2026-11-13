# Scoping: `uniformization` from `Hom(π₁ X, ℝ) = 0` without `isFreeGroup_fundamentalGroup`

Repo `/home/rado/jordan_pick` at b4f4970. Labels used below: **[V]** means verified by reading code or by a Lean experiment. **[I]** means inferred or planned and not checked.

## 0. Headline

* Simple connectivity is consumed in exactly **five places** on the `uniformization_key` path. Four of them already have hom-trivial replacements (class (a), or a retract transfer). The fifth is the class-(b) "T3" step, `exists_phi_of_green` (Phi.lean:54).
* T3 is **not a torsion problem in this situation**. The S¹-valued modulus monodromy comes with a natural ℝ-lift once you have a single continuous "unit vortex" `τ : U∖{x₀} → S¹` of degree +1 at the pole. This is the topological shadow of jjmath's vortex transport. With τ, `per(γ) − 2π·deg(τ∘γ)` is an honest ℝ-valued hom on π₁(U) (pole included). `HomTrivialLoops U` (already delivered by the retraction) kills it. No de Rham theory, no van Kampen, no surface classification.
* **The HomTrivial layer is not in the build and does not compile at the current pin [V].** `.lake/build` has no oleans for `RMT/HomTrivial`, `RMT/HomTrivialRMT`, `Surface/PhiHomTrivial` or `Surface/Fill/HomTrivialEngines`. Nothing imports them. Compiling `RMT/HomTrivial.lean` standalone fails in two ways:
  - `private def windEnd` is used in public statements under the module system.
  - After de-privatising it, 3 errors remain, because `FundamentalGroup X x` is now `End (FundamentalGroupoid.mk x)`, a structure with `.of`/`asHom`. Patterns like `induction ζ using Quotient.ind` and `⟦γ⟧ : FundamentalGroup` break.

  The fix is a mechanical port, but it must be done first.
* Estimated total for the route: **~1.5k–2.7k new lines**, versus a Stein / Andreotti–Frankel project for freeness.

## 1. Where simple connectivity is consumed

The call chain is `uniformization_key` (Main.lean:49) → `exists_uniformizer` (Limit.lean:665) → `exists_piece_exhaustion` / `stepPiece` (Limit.lean:257) → `exists_simply_connected_piece` (Fill.lean:54). Then `exists_normalized` (Limit.lean:280) → `exists_biholo_ball` (Biholo.lean:44). Separately, `uniformization_of_key` → `dichotomy_of_diffeo_opens` (Dichotomy.lean:420).

I checked binder usage with a meta script over the proof terms, using `import all` (scratch `unused.lean`) **[V]**:

| # | Site | What it needs | Class | Hom-trivial replacement |
|---|------|---------------|-------|-------------------------|
| 1 | `isPreconnected_frontier_component_compl_closure` EndConnectedFinal.lean:216, used only at :503 via `lift_endpoint_eq_of_simplyConnected` (Parity.lean:52) | every real lift of `τ∘δ` (`τ : X → Circle`) closes up | (a) | `lift_endpoint_eq_of_homTrivial` HomTrivialEngines.lean:176 (needs port) |
| 1′ | `exists_end_collapse_of_rayCollar` RayCollar.lean:519, `exists_end_collapse` EndCollapse.lean:414, `exists_retraction_onto_closure` EndCollapse.lean:440 | the binder is used, but **only** to forward to #1 | (a) | — |
| 2 | `isSimplyConnected_of_retract` Retraction.lean:77 (Fill.lean:86) | π₁(X)=1 ⇒ π₁(closure V)=1 | (c) as stated | `homTrivialSpace_of_retract` HomTrivial.lean:311 |
| 3 | `isSimplyConnected_of_closure` Push.lean:552 (Fill.lean:87) | π₁(closure V)=1 ⇒ π₁(V)=1 | (c) as stated | `homTrivialLoops_of_closure_push` HomTrivialEngines.lean:226; the combination of #2 and #3 is `homTrivialLoops_of_retract_closure` :288 |
| 4a | `exists_phi_of_green` Phi.lean:54 (Biholo.lean:54) | global section of the modulus covering `ModEtale.proj`, whose deck group is UC ≅ S¹ | **(b) = T3** | **missing** (`exists_phi_of_green_of_monodromyTrivial` PhiHomTrivial.lean:113 reduces it to `ModulusMonodromyTrivial`) |
| 4b | `exists_biholo_ball` Biholo.lean:144–150 | RMT on `φ₀ '' V` | (a): log / √ branches only | `HomTrivialLoops.of_homeomorph` HomTrivial.lean:362 + `exists_bijOn_unitBall_map_eq_zero_of_homTrivial` HomTrivialRMT.lean:225 |
| 5 | `dichotomy_of_diffeo_opens` Dichotomy.lean:427–440 | RMT on `D ≅ X` | (a) | same as 4b |

Other facts:

* `exists_normalized` (Limit.lean:280) has an unused `[SimplyConnectedSpace X]` from the section variable **[V]**. It uses only `hVsc`.
* `nonempty_rayCollar_of_end` (EndCollapse.lean:97) does **not** take `[SimplyConnectedSpace X]` at all **[V]**.
* `exists_level_piece_regular_frontier`, `finite_ends`, `exists_periodic_param`, `collapse_of_rayCollar`, and the Koebe/Montel/Hurwitz parts of Limit have no simple-connectivity binder **[V]** (grep).

**Experiment [V]** (scratch `EndHT.lean`). I copied `isPreconnected_frontier_component_compl_closure`, `exists_end_collapse_of_rayCollar`, `exists_end_collapse` and `exists_retraction_onto_closure`, and replaced `[SimplyConnectedSpace X]` with the bare hypothesis

    hXh : ∀ {τ : X → Circle}, Continuous τ → ∀ {x} (δ : Path x x) (Λ : C(I, ℝ)),
          (∀ t, Circle.exp (Λ t) = τ (δ t)) → Λ 1 = Λ 0

The file compiles with no errors. So the whole retraction is available under hom-triviality, because `lift_endpoint_eq_of_homTrivial` proves exactly `hXh` from `HomTrivialSpace X`.

## 2. What the HomTrivial layer delivers, and what is missing

Delivered (proved sorry-free at the 2026-07 pin; needs a port, see §0):

* `HomTrivialLoops`, `HomTrivialSpace`, log and n-th-root branches.
* Transfers: simply connected ⇒ hom-trivial, retract, homeomorphism.
* RMT under `HomTrivialLoops` + `IsConnected`.
* Circle-lift engine; closure→V push transfer; retract corollary.
* φ from `ModulusMonodromyTrivial`.

Missing:

* **M1 (T3)**
  ```lean
  theorem modulusMonodromyTrivial_of_homTrivial [T2Space X] {U : Set X} {x₀ : X} {G : X → ℝ}
      (hUo : IsOpen U) (hUconn : IsConnected U) (hx₀ : x₀ ∈ U)
      (hG : IsGreenFunction U x₀ G) (hU : HomTrivialLoops U)
      (hτ : ∃ τ : X → Circle, ContinuousOn τ (U \ {x₀}) ∧ PhaseDegreeOne τ x₀) :
      ModulusMonodromyTrivial G x₀ U
  ```
  Here `PhaseDegreeOne τ a := ∃ e ∈ riemannAtlas X, a ∈ e.source ∧ ∃ k : X → Circle, ContinuousAt k a ∧ ∀ᶠ z in 𝓝[≠] a, τ z = phase (e z - e a) * k z`.
* **M2 (vortex)**
  ```lean
  theorem exists_unit_vortex [T2Space X] [ConnectedSpace X] {a b : X} (hab : a ≠ b) :
      ∃ τ : X → Circle, ContinuousOn τ {a, b}ᶜ ∧ PhaseDegreeOne τ a
  ```
  Apply it with `b ∉ closure U`. Such a `b` exists because `closure U` is compact and X is not.
* **M3 (plumbing)**
  - `HomTrivialSpace X` from the harness's single-basepoint `Subsingleton` (`fundamentalGroupMulEquivOfPathConnected`).
  - Hom-trivial versions of the Fill / Limit (`GoodPiece.simplyConnected` → `HomTrivialLoops`) / Biholo / Dichotomy statements, by generalising the five sites above.

## 3. Ways to close the gap

**(i) The jjmath period argument** (GreenConjugateVortex.lean:45 docstring). jjmath transports a coordinate vortex from the pole to infinity ("escaping atlas vortex chain") to get a global circle phase. It compares the Green angular class with the vortex class on a punctured disk by annular de Rham Mayer–Vietoris. Then H¹_dR = 0 on exhaustion members (H1ZeroExhaustion.lean, via annular MV when removing exterior ends) makes *dG − vortex exact, so the periods lie in 2πℤ.

What we already have:
* the log-pole chart `hG.log_pole` and the pole branch `ψ = e·exp(−W)` (PhiCover.lean:123);
* the `ModEtale` covering and UC rigidity (PhiEtale.lean:258, PhiCover.lean:222);
* hom-triviality of pieces by retraction, which replaces their annular MV.

Porting their forms is not needed. Take the idea, not the code.

**(ii) The ℝ-valued period hom: this is the recommended route.** As posed ("vanish on loops that don't wind around the pole") it is ill-defined without extra data. On U∖{x₀}, "winding around x₀" is only defined relative to an arc from x₀ out of U, i.e. a vortex τ. With τ, define the twisted map Σ on the étale space: `Σ(q) = phase(eval q) · τ(proj q)⁻¹`. It extends continuously over x₀, because ψ_pole = e·exp(−W) and τ = phase(e)·k. Σ is UC-equivariant. Real lifts of Σ along lifted loops give `r : π₁(U, b) → ℝ`, with `exp(i r) = ` the UC-monodromy. `HomTrivialLoops U` ⇒ r = 0 ⇒ the monodromy is trivial.

The subtlety that ⋆dG lives only on U∖{x₀} goes away because the corrected angle extends across the pole. The covering is over U itself, so no van Kampen is needed. The hypothesis on X reaches U through the existing retraction.

**(iii) Torsion-free H₁.** You need `Hom(π₁, ℝ/ℤ) = 0`, which follows from H²(·;ℤ) = 0 (Bockstein) or from classification of bordered surfaces. Neither is in Mathlib. Large. Not needed given (ii).

**(iv) Retraction.** It already gives `HomTrivialSpace (closure V)` and `HomTrivialLoops V`. Upgrading to π₁ = 1 requires π₁ of a compact bordered surface to be free, which means classification or a spine. Large. Not needed: every consumer except T3 is satisfied by hom-triviality, and T3 by (ii).

**(v) Other options.**
* Hubbard §1.5–1.7 is not in `hubbard-ch1.txt` (it stops at §1.3).
* Anghel–Stan (anghel-stan.txt ≈ l.380–400) uses π₁ = 1 through disk extension, so it is no help.
* A dipole Green function (singularity Re 1/z) has no 2π period at the pole, so a meromorphic-conjugate ℝ-torsor needs no τ. But it needs a new Perron existence result and a new injectivity proof, which is bigger than M2.
* Freeness via Stein / Andreotti–Frankel (Main.lean docstring) is a far larger project.

## 4. Recommendation and lemma breakdown

| Step | Content | Size | Risk |
|------|---------|------|------|
| L0 | Port the four HomTrivial files (1281 lines) to the `End`-structure `FundamentalGroup` and the module system; add them to the import graph | 50–200 changed lines, ½–1 day | low |
| L1 | `homTrivialSpace_of_subsingleton` (basepoint change) | ~40 | low |
| L2 | Generalise EndConnectedFinal:216, RayCollar:519, EndCollapse:414/440 to `HomTrivialSpace X`; add `exists_homTrivial_piece` via `homTrivialLoops_of_retract_closure` | ~100 | low (**verified** by scratch) |
| L3 | M2 `exists_unit_vortex` (details below) | 500–900 | medium |
| L4 | Abstract ℝ-torsor section lemma (details below) | 250–400 | low–medium |
| L5 | Σ on `ModEtale` (details below) | 400–700 | **highest** |
| L6 | Biholo / Limit / Dichotomy / Main rewiring; `uniformization` sorry-free; `uniformization_key` re-derived via `homTrivialSpace_of_simplyConnected` | 200–300 | low |

**L3 details.**
* A single-chart vortex pair: `phase((z−a)/(z−b))`, cut off to 1 by `exp(iχ·Im Log)`. This works on the annulus because `|a−b| < |z−b|` there, so the principal Log applies.
* A chart-change lemma: `(T w − T w₀)/(w − w₀)` is continuous and nonvanishing.
* A clopen chain argument in the connected X.

**L4 details.** Let `p : E → U` be a covering, with a continuous ℝ action by deck maps that is free and transitive on fibres, and `HomTrivialSpace U`. Then a continuous section exists. The proof uses `IsCoveringMap.monodromy` additivity, mirroring `windEnd_mul`, followed by `existsUnique_continuousMap_lifts_of_range_le`.

**L5 details.**
* Prove continuity of Σ, including over x₀.
* Either prove that the pullback `{(q,t) | Σ q = exp t}` is a covering of U (trivialise over chart disks with a real lift of Σ_ψ), or rebuild an `AngleEtale` modelled on PhiEtale.
* Conclude M1.

The main risk is L5: germ-space topology and continuity over the pole fibre, plus the pullback-covering proof, since Mathlib has no pullback or composition lemmas for `IsCoveringMap` (checked `Topology/Covering/`). L3 is fiddly but elementary.

Verified versus inferred:
* **Verified:** the consumer inventory; binder usage; the hom-trivial drop-in for the retraction; that the HomTrivial layer is unbuilt and broken.
* **Inferred:** the mathematics of M1/M2, which is standard and matches jjmath's architecture, and all size estimates.

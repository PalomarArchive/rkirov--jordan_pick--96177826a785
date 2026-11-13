# Design: building `TubeData X Z CZ γ p` from the anchored ray

Read-only design. Files read: `Fill/RayBuild.lean`, `Fill/RayCollar.lean`, `Fill/Collapse.lean`
(docstring of `exists_end_collapse`), `Fill/BoundaryEntry.lean`, `Fill/PolyRay.lean` (PLSeg,
halfRect, SimpleRayData), `Fill/ProperRay.lean`, `Fill/CircleParam.lean`
(`exists_periodic_param`), `Rado/Surface/Charts.lean` (`transition_analyticAt`).

---------------------------------------------------------------------------------------------

## 0. Executive summary

1. **The coordinates `sm, tm, sp, tp` are vacuous.** Take `tm = tp = 0` and get `sm, sp` by
   Tietze (data `0` on `R`, `(γ|[0,ε])⁻¹ / ε` on `Sm ∩ CZ`). The only real content is the
   **sets**. (The `exists_end_collapse` docstring says the same; this design adopts it.)
2. **γ is abstract.** `exists_end_collapse_of_rayCollar` (`RayCollar.lean:528`) takes
   `hA : ∀ γ, Continuous γ → Periodic γ 1 → range γ = frontier Z → InjOn γ (Ico 0 1) → …`.
   No lemma relates γ to any chart. What exists is purely topological: γ is continuous and
   injective on `Ico 0 1`. That is enough. Near `p` the frontier is the line `re = c`
   (`halfdisk_end_eq`), so `u t := (ψ (γ t)).im` is continuous and injective on `[-ε₀, ε₀]`,
   hence strictly monotone (`ContinuousOn.strictMonoOn_of_injOn_Icc'`). Then
   `ψ '' γ '' [0,ε] = {c} × uIcc y₀ (u ε)` and `ψ '' γ '' [-ε,0] = {c} × uIcc (u (-ε)) y₀`,
   on opposite sides of `y₀`. The corner box's height is *chosen from γ*, with different
   heights above and below. One `ε` therefore works, and no reparametrisation is needed.
3. **The hard point is junctions, and it is worse than the docstrings say.**
   - `PolyRay.lean:229-235` and `Collapse.lean:431-436` say side consistency "comes for
     free" because `i·(b−a)` is preserved by orientation-preserving transitions. That is a
     first-order statement. It does not make fixed-width rectangles glue.
   - A rectangle around seg n that reaches `q_n` always contains points of seg n+1, which
     passes through `q_n`. So rectangles must stop short of junctions, and a genuine
     junction neighbourhood model is required.
   - At a two-chart junction, seg n+1 is a *curved* analytic arc in chart `e n`. It can be
     **tangent** to seg n: a cusp is allowed by `hadj`, e.g. `T z = z + i z²`. So the planned
     "disk sectors" are not enough as stated.
   - The fix is a **polar side function** on a chart disk around `q_n`. It needs one
     analytic lemma: the curved arc is radially monotone, which follows from the strict
     derivative of the analytic transition.
4. **Side consistency is handled without orientation arguments.** Each piece gets a sign
   `±1` (a "flip"), chosen recursively. The flip is determined at the overlap by a
   connectivity argument plus one "both signs occur" fact. This removes every
   orientation-preservation proof.
5. **Recommended architecture: hybrid of (a) and (b) with a small (d).**
   - Build a clopen side partition `A ⊔ B = W \ R` of an open tube `W`. `W` is a chain of
     open pieces: rectangle, junction disk, rectangle, junction disk, …
   - Set `Sm := R ∪ closure (A ∩ N)` and `Sp := R ∪ closure (B ∩ N)` for a closed `N`.
   - A generic, chart-free assembly lemma then discharges every `TubeData` field.
   - Estimated total: **~1700–2000 lines**, about the size of `PolyRay.lean`.

No `TubeData` field is false for this ray. The issues to flag are interface redundancy and
over-optimistic docstrings; see §7.

---------------------------------------------------------------------------------------------

## 1. What `collapse_of_rayCollar` actually uses (RayCollar.lean:219ff)

| field | use |
|---|---|
| `hRcl`, `hSmcl`, `hSpcl` | closedness of `Bs` in `Y`; `R` closed for `Rᶜ ∈ 𝓝 x` |
| `hpR`, `hRZ` | `R ∩ CZ = {p}` (`hRCZ`) |
| `hRSm`, `hRSp` | continuity of `Ψ` at ray points (`hcm`, `hcp`) |
| `hSmZ`, `hSpZ` | `Sm \ R ⊆ Y` |
| `hSmSp` | `d` well defined on `P_Sp \ P_Sm`, gluing of `dm`/`dp` |
| `dm`, `dp` and their continuity, range, `R`-values, `CZ`-values | Tietze data, `Ψ = id` on `CZ`, `Ψ → p` at `R` |
| `hCZcover` | `Ψ = id` on all of `CZ`; coverage near `p` |
| `hcov`, `hcovp` | `hcovR`: every ray point has `Sm ∪ Sp` as a `𝓝[cZ]`-neighbourhood |

All of these are needed. The only simplification is that `dm`/`dp` (and in `TubeData`, the
fields `sm, tm, sp, tp`) can be produced from the sets by Tietze. Proposed interface,
optional but cleaner:

```lean
structure TubeSets (X) [TopologicalSpace X] (Z CZ : Set X) (γ : ℝ → X) (p : X) where
  R Sm Sp : Set X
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

theorem nonempty_tubeData_of_tubeSets [T2Space X] [MetrizableSpace X]
    (hZo : IsOpen Z) (hCZ : CZ = frontier Z) (hγc : Continuous γ) (hγp : Periodic γ 1)
    (hγr : range γ = CZ) (hγi : InjOn γ (Ico 0 1)) (hp : γ 0 = p)
    (ts : TubeSets X Z CZ γ p) : Nonempty (TubeData X Z CZ γ p)
```

**L0 proof (~100 lines).**
- `tm = tp = 0`.
- `γ` restricted to `Icc 0 ε` is a closed embedding (`Continuous.isClosedEmbedding` on the
  compact subtype; injective since `ε < 1`). Its inverse `θm` is continuous on
  `Γm := γ '' Icc 0 ε`. Do the same for `θp` on `γ '' Icc (1-ε) 1`.
- `R ∩ Γm = {p}`, using `hRZ` and `Z ∩ CZ = ∅`, and `θm p = 0`. So the data `0` on `R` and
  `θm/ε` on `Γm` is continuous on the closed set `R ∪ Γm`, by
  `ContinuousOn.union_of_isClosed` or `ContinuousOn.piecewise`.
- Extend with `ContinuousMap.exists_restrict_eq` (as `RayCollar.lean` does) and clamp with
  `max 0 (min 1 ·)`.
- `hCZm` holds because `Sm ∩ CZ ⊆ Γm`.
- Do the same for `sp` with `(1 − θp)/ε`. Then `γ (1 − ε·sp x) = γ (θp x) = x`.

---------------------------------------------------------------------------------------------

## 2. Alternatives weighed

**(a) Thin closed rectangles per segment plus sectors at junctions.**
- *Rectangles*: `PLSeg.halfRect` and `exists_halfRect_width` exist and are good.
- *Sectors are wrong as stated.*
  - At a junction the two segments are straight in **different** charts. In either chart one
    of them is an analytic arc `T(segment)`, which can be tangent to the other (a cusp).
  - A sector decomposition needs both pieces to be rays in one chart. For a curved arc this
    needs the polar model of §4.
  - Gluing *closed* pieces directly also forces proofs that every pairwise intersection lies
    in `R`, including cross-chart intersections of thin rectangles near junctions. That is
    painful.

**(b) Signed-side function or clopen partition plus closures.**
- This is the right way to *assemble*. Given open `W ⊇ R \ {p}` and open disjoint `A, B`
  with `A ∪ B = W \ R`:
  - `Sm := R ∪ closure (A ∩ N)` is closed for free.
  - `closure (A∩N) ∩ closure (B∩N) ⊆ R` is automatic off `CZ`.
  - `hcov`/`hcovp` follow because `N` is a neighbourhood.
- No shape bookkeeping is needed. It still needs the partition, i.e. local models plus
  gluing, which is (a)'s content done with *open* pieces and *signs*.

**(c) A smoother arc.**
- No gain. Two-sidedness of a C¹ arc needs a tubular-neighbourhood or implicit-function
  theorem for curves, which is strictly more work.
- Chart switches cannot be eliminated. Every chart switch is a two-chart junction, because
  straightness is chart-relative and transitions are not affine. A straight piece in `e n`
  continued straight in `e (n+1)` always has a corner or bend at the switch.

**(d) Weaken the interface.**
- Worth doing in a minor way: `TubeSets` plus Tietze (L0).
- `RayCollar`'s `dm`/`dp` could also be removed the same way, but `rayCollar_of_tubeData`
  is already proved, so going through `TubeData` costs nothing.
- Separate `εm`, `εp` are unnecessary (see §3).
- Collapsing the far ray to a point, instead of cutting all the way, is **impossible**. It
  would null-homotope the degree-one boundary loop. So the cut must run to infinity, and
  sides are needed along the whole ray.

**Recommendation: (b) for assembly, open (a)-pieces for the partition, polar junction disks,
flips for consistency, and `TubeSets` plus Tietze for the coordinates.**

---------------------------------------------------------------------------------------------

## 3. The circle edge and γ

**Facts.**
- `exists_end_collapse_of_rayCollar` obtains γ from `exists_periodic_param`
  (`CircleParam.lean:1887`). That lemma gives only `Continuous`, `Periodic 1`, `range`, and
  `InjOn (Ico 0 1)`.
- `hA` must hold for **every** such γ, with `p = γ 0`.
- There is **no** lemma relating γ to the `im` coordinate of the half-disk chart. γ is built
  from the conjugate-harmonic étale space, but that is not exported. Do not try to export
  it; the topological argument below is cheaper.

**Lemma C1 (periodic injectivity, ~25 lines).**
```lean
lemma injOn_Icc_symm_of_periodic {γ : ℝ → X} (hγp : Periodic γ 1)
    (hγi : InjOn γ (Ico 0 1)) {a : ℝ} (ha : a < 1/2) : InjOn γ (Icc (-a) a)
```
Shift negative parameters by `+1` into `[1-a, 1) ⊆ Ico 0 1`, then compare.

**Lemma C2 (γ is vertical and monotone near 0, ~120 lines).** With ψ, r, `hψpre`, `hbtgt`,
`hclos` from `exists_halfdisk_chart`, and `p = γ 0 ∈ frontier Z`:
```lean
lemma exists_gamma_vertical … :
  ∃ ε₀ ∈ Ioo 0 (1/2), (∀ t ∈ Icc (-ε₀) ε₀, γ t ∈ ψ.source ∧ ψ (γ t) ∈ ball (ψ p) r'
      ∧ (ψ (γ t)).re = c) ∧
    (StrictMonoOn (fun t => (ψ (γ t)).im) (Icc (-ε₀) ε₀) ∨
     StrictAntiOn (fun t => (ψ (γ t)).im) (Icc (-ε₀) ε₀))
```
- Continuity of `ψ ∘ γ` at 0 gives the ball. The second conjunct of `halfdisk_end_eq` gives
  `re = c`.
- Injectivity of `u` comes from C1 plus `ψ.injOn`. Then use
  `ContinuousOn.strictMonoOn_of_injOn_Icc'`.

**Corollary C3 (~40 lines).** For `0 < ε ≤ ε₀`:
- `ψ '' (γ '' Icc 0 ε) = {z | z.re = c ∧ z.im ∈ uIcc y₀ (u ε)}`, and the same with
  `Icc (-ε) 0` and `u (-ε)`.
- `(u ε - y₀) * (u (-ε) - y₀) < 0`.
- `γ '' Icc (1-ε) 1 = γ '' Icc (-ε) 0` by periodicity.

Use `intermediate_value_uIcc` together with monotonicity.

**The corner box.**
- Let `y_lo := min (u ε) (u (-ε))` and `y_hi := max …`, and `Q := ψ.symm '' ([c-w, c] ×ℂ [y_lo, y_hi])`.
- Then `Q ∩ CZ = Γ := γ '' Icc (-ε) ε` exactly.
- The half `{(im − y₀)·(u ε − y₀) ≥ 0}` meets `CZ` in `γ '' [0,ε]`, which becomes the `Sm`
  side. The other half meets it in `γ '' [1-ε,1]`, which becomes the `Sp` side.
- Choose `ε` small enough that `[y_lo,y_hi] ⊂ (y₀-δ₀, y₀+δ₀)`, the half-width of the first
  open rectangle `Rect_0`.
- The orientation of `A` (the `m` side) at `Rect_0` is fixed by `sign (u ε − y₀)`. This is
  the initial flip `flip 0` of the chain.
- No reparametrisation, homeomorphism or extra `εm`/`εp` is needed. The two arc heights
  differ, and that is fine.

---------------------------------------------------------------------------------------------

## 4. The junction model (the genuinely hard part)

Setting at junction `q = q_n`:
- Use chart `e n` and the normalised coordinate `ζ(w) := (w − b_n)/(a_n − b_n)`.
- seg n is `ζ ∈ [0,1] ⊂ ℝ`, arriving at `ζ = 0`.
- The transition is `T := e n ∘ (e (n+1)).symm`. It is `AnalyticAt` at `a_{n+1}` by
  `transition_analyticAt` (`Rado/Surface/Charts.lean:49`).
- seg n+1 in ζ-coordinates is `c t := ζ (T (lineMap a_{n+1} b_{n+1} t))`.

**L3 (radial monotonicity, ~140 lines).**
```lean
lemma strictMonoOn_norm_sub_of_hasStrictDerivAt {T : ℂ → ℂ} {T' w₁ v : ℂ}
    (hT : HasStrictDerivAt T T' w₁) (hT' : T' ≠ 0) (hv : v ≠ 0) :
    ∃ t₀ > 0, StrictMonoOn (fun t : ℝ => ‖T (w₁ + t • v) - T w₁‖) (Icc 0 t₀)
```
- Get `hT` from `AnalyticAt.hasStrictDerivAt`.
- Get `T' ≠ 0` from the chain rule with the inverse transition (also analytic), about 30
  lines.
- The proof uses `hasStrictFDerivAt_iff_isLittleO` with `η‖v‖ < ‖T'v‖/3`:
  - `c t − c t' = (t−t')·a + E` with `‖E‖ ≤ η(t−t')‖v‖`.
  - `u' := c t'/‖c t'‖` satisfies `‖u' − a/‖a‖‖ ≤ 2η‖v‖/‖a‖`.
  - So `‖c t‖ ≥ Re (c t · conj u') ≥ ‖c t'‖ + (t−t')(‖a‖ − 3η‖v‖)`.
- Use `Complex.re_le_norm`.

**L4 (polar side function, chart-free, ~220 lines).** In ℂ, with
`β ζ := arg (−ζ) + π ∈ (0, 2π]`, continuous off `[0,∞)` (`Complex.continuousAt_arg` on
`slitPlane`):
```lean
lemma polar_side {ρ t₁ : ℝ} {c : ℝ → ℂ} (hρ : 0 < ρ) (hc : ContinuousOn c (Icc 0 t₁))
    (hc0 : c 0 = 0) (hmono : StrictMonoOn (‖c ·‖) (Icc 0 t₁)) (hct₁ : ‖c t₁‖ = ρ)
    (hoff : ∀ t ∈ Ioc 0 t₁, c t ∉ Ici (0:ℝ).map ofReal) :
    ∃ σ : ℂ → ℝ,
      ContinuousOn σ (ball 0 ρ \ ({0} ∪ ofReal '' Ioo 0 ρ)) ∧
      (∀ ζ ∈ ball 0 ρ \ ({0} ∪ ofReal '' Ioo 0 ρ), σ ζ = 0 ↔ ζ ∈ c '' Ico 0 t₁) ∧
      -- both signs near every arc point:
      (∀ ζ₀ ∈ (ofReal '' Ioo 0 ρ) ∪ c '' Ioo 0 t₁, ∀ U ∈ 𝓝 ζ₀,
          (∃ ζ ∈ U \ R₀, σ ζ < 0) ∧ (∃ ζ ∈ U \ R₀, 0 < σ ζ))
  -- R₀ := {0} ∪ ofReal '' Ioo 0 ρ ∪ c '' Ico 0 t₁
```
- Define `σ ζ := β ζ − β (c (τ ‖ζ‖))`, where `τ` is the inverse radial parametrisation.
  `τ` is continuous via `Continuous.homeoOfEquivCompactToT2` on `Icc`, or monotone-surjective
  continuity.
- Zero set: `β` and `‖·‖` determine ζ (`Complex.ext_norm_arg` applied to `−ζ`).
- Test points: `s·e^{i(φ±κ)}` with `κ → 0`.
- Cusps (ψ(s) → 0 or 2π as s → 0) cause no problem, because only `s > 0` is used.

**Junction disk.** `J_n := (e n).symm '' (ζ⁻¹ ball 0 ρ_n)`, with `ρ_n` chosen so that:
- `ρ_n < 1` and the closed disk lies in `(e n).target`;
- the closed disk avoids every segment other than n and n+1. Use local finiteness:
  `⋃_{m∉{n,n+1}} seg m` is closed and misses `q_n`;
- seg n+1 beyond `t₀` (from L3) avoids it. That part is compact and misses `q_n`;
- it lies in `Z ∩ G_n ∩ G_{n+1} ∩ ball_d(q_n, ½ d(q_n, q_{n±1}))`, and away from
  `ψ.symm '' closedBall (ψ p) (ρ/2)`;
- `ρ_n = ‖c t₁‖` for some `t₁ ≤ t₀` (intermediate value theorem).

Then `J_n ∩ R = {q_n} ∪ c₁ ∪ c₂`, with `c₁ = ζ⁻¹ (0,ρ_n)` on seg n and `c₂ = c '' (0,t₁)`
on seg n+1. The side function on `J_n \ R` is `σ_J ∘ ζ ∘ e n`.

(`ψ` here means the junction angle function, not the boundary chart; rename in Lean.)

---------------------------------------------------------------------------------------------

## 5. The chain of open pieces

Notation: in its own chart, `Rect_n(I, δ) := (e n).symm '' {lineMap a b u + v·i(b−a) | u ∈ I, |v| < δ}`.
Its sign is `σ_R,n x := Im (((e n) x − a_n)/(b_n − a_n))`, which is `v`. It is continuous on
the piece and vanishes there exactly on seg n.

**Pieces** (`P (2n) = Rect_n`, `P (2n+1) = J'_n`):
- `Rect_n := Rect_n((u_s n, u_e n), δ_n)`.
  - `u_e n` is the parameter where seg n is at ζ-radius `ρ_n/2` from `q_n`.
  - For `n ≥ 1`, `u_s n` is the parameter of the point `m_{n−1}` of seg n at J-radius
    `ρ_{n−1}/4` from `q_{n−1}` (via `τ`). For `n = 0`, `u_s 0 = 0`, which is the point `p`.
  - In ψ-coordinates `Rect_0` is the open box `(c − σ u_e, c) × (y₀ ± σδ₀)`.
- `J'_n := J_n \ (e (n+1)).symm '' closedRect_{n+1}([u'_n, u_e (n+1)], δ_{n+1})`.
  - Here `u'_n` is the parameter of seg n+1 at J-radius `ρ_n/2`.
  - This is "the J′ trick". It confines the cross-chart overlap with `Rect_{n+1}` to the box
    `Box_n := Rect_{n+1}((u_s, u'_n), δ_{n+1})`, which is convex in chart `e (n+1)` and
    lies in `J_n`.

**Overlaps** (only consecutive pieces meet):
- **I1**: `Rect_n ∩ J'_n ⊆ Rect_n ∩ J_n`. This is in the **same chart**, and both halves
  are convex, hence preconnected. Use the "both signs" clause of L4 at a `c₁` point of
  radius `3ρ_n/4`.
- **I2**: `J'_n ∩ Rect_{n+1} ⊆ Box_n ⊆ J_n`. The halves of `Box_n` are convex in chart
  `e (n+1)`. Use L4 "both signs" at a `c₂` point inside `Box_n`.
- Everything else is disjoint:
  - `G_n` sets handle far pairs (from L8a with conflict `|n−m| ≥ 2`).
  - Consecutive rectangles are separated by the half-gap trick on the compact stems
    `S_n := seg n([u_s,u_e])`.
  - Consecutive J's are separated by the metric radius `½ d(q_n,q_{n±1})`.
  - `Rect_n ∩ R = seg n ∩ Rect_n` holds because `S_n` misses the closed set `⋃_{m≠n} seg m`.

**L5 (opposite halves, generic, ~50 lines).**
```lean
lemma sign_dichotomy {U H₁ H₂ : Set X} {f g : X → ℝ} (hU : U ⊆ H₁ ∪ H₂)
    (h₁ : IsPreconnected H₁) (h₂ : IsPreconnected H₂)
    (hf1 : ∀ x ∈ H₁, 0 < f x) (hf2 : ∀ x ∈ H₂, f x < 0)
    (hg : ContinuousOn g (H₁ ∪ H₂)) (hg0 : ∀ x ∈ H₁ ∪ H₂, g x ≠ 0)
    (hboth : (∃ x ∈ H₁ ∪ H₂, g x < 0) ∧ (∃ x ∈ H₁ ∪ H₂, 0 < g x)) :
    (∀ x ∈ U, 0 < f x ↔ 0 < g x) ∨ (∀ x ∈ U, 0 < f x ↔ g x < 0)
```
`IsPreconnected` plus a continuous non-vanishing function gives a constant sign
(`IsPreconnected.eq_one_or_eq_neg_one` style, or `intermediate_value`).

**Flips.**
- `flip 0 := sign (u ε − y₀) * (−1)`. The `−1` is there because `σ_R,0 = −(im − y₀)/σ`.
- `flip (i+1) := if agree i then flip i else −flip i`, where
  `agree i := ∀ x ∈ (P i ∩ P (i+1)) \ R, (0 < raw i x ↔ 0 < raw (i+1) x)`.
- L5 shows `agree i ∨ antiAgree i`, so `σ i := flip i * raw i` agree on overlaps.

**L6 (chain partition, generic, ~80 lines).**
```lean
lemma sidePartition_of_chain {R : Set X} (hR : IsClosed R) (P : ℕ → Set X) (σ : ℕ → X → ℝ)
    (hPo : ∀ i, IsOpen (P i)) (hσc : ∀ i, ContinuousOn (σ i) (P i \ R))
    (hσ0 : ∀ i, ∀ x ∈ P i \ R, σ i x ≠ 0)
    (hfar : ∀ i j, i + 2 ≤ j → Disjoint (P i) (P j))
    (hagree : ∀ i, ∀ x ∈ (P i ∩ P (i+1)) \ R, (0 < σ i x ↔ 0 < σ (i+1) x)) :
    let A := ⋃ i, {x ∈ P i \ R | σ i x < 0}; let B := ⋃ i, {x ∈ P i \ R | 0 < σ i x}
    IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = (⋃ i, P i) \ R
```

**L8 (smallness, ~250 lines).**
- *L8a, half-gap separation, generic (~60 lines).* In a metric space (letI
  `metrizableSpaceMetric`), for compact `K i` and closed `F i ⊇ ⋃_{j conflicting} K j` with
  `Disjoint (K i) (F i)`, take `H i := thickening (δ i / 2) (K i)` where
  `thickening (δ i) (K i) ⊆ (F i)ᶜ` (`IsCompact.exists_thickening_subset_open`). Then
  `H i ∩ H j = ∅` for conflicting pairs.
  - Use it for `G_n`, with segments and conflict `|n−m| ≥ 2`, `F` closed by local
    finiteness.
  - Use it for consecutive stems `S_n`.
- *L8b, per-junction choice (~150 lines).* Existence of `ρ_n, t₁, τ, u_e n, u'_n, u_s (n+1)`
  with all the properties of §4 and §5. Choose them by `choose` over `n`. There is no
  recursion, because junction data depend only on the ray.
- *Width choice.* Choose `δ_n` per n (again by `choose`, no recursion) using
  `exists_halfRect_width` on the sub-PLSegs `splitL`/`splitR` with
  `U := Z ∩ G_n ∩ H_n ∩ (⋃_{m≠n} seg m)ᶜ ∩ (ψ.symm '' closedBall … )ᶜ`. For the box, also
  intersect with `J_{n−1}`.
- Only the flips are recursive (`Nat.rec`).

---------------------------------------------------------------------------------------------

## 6. Assembly

**L1 (sets from a side partition, chart-free, ~150 lines).**
```lean
lemma tubeSets_of_sides [T2Space X] {Z CZ R W A B N Γm Γp : Set X} {γ} {p} {ε}
    (hZo : IsOpen Z) (hZCZ : Disjoint Z CZ) (hRcl : IsClosed R) (hpR : p ∈ R) (hRZ : R \ {p} ⊆ Z)
    (hWo : IsOpen W) (hWZ : W ⊆ Z) (hRW : R \ {p} ⊆ W)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hABW : A ∪ B = W \ R)
    (hNcl : IsClosed N) (hNsub : N ⊆ W ∪ R ∪ Γm ∪ Γp)
    (hNnhds : ∀ r ∈ R \ {p}, N ∈ 𝓝 r) (hNp : ∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ N)
    (hΓm : Γm = γ '' Icc 0 ε) (hΓp : Γp = γ '' Icc (1-ε) 1) (hΓCZ : Γm ∪ Γp ⊆ CZ)
    (hAΓ : closure (A ∩ N) ∩ Γp ⊆ {p}) (hBΓ : closure (B ∩ N) ∩ Γm ⊆ {p})
    (hΓmA : Γm \ {p} ⊆ closure (A ∩ N)) (hΓpB : Γp \ {p} ⊆ closure (B ∩ N))
    (hγ : …periodic/injective/range…) (hε : 0 < ε) (hε1 : ε < 1) :
    TubeSets X Z CZ γ p   -- Sm := R ∪ closure (A ∩ N), Sp := R ∪ closure (B ∩ N)
```
- `hSmSp`: a point of `N` lies in `W \ R` (then it is in `A` or `B`, which are open), in
  `R`, or in `Γm ∪ Γp`. In the last case use `hAΓ`/`hBΓ` and `Γm ∩ Γp = {p}`.
- `hSmCZ`: `N ∩ CZ ⊆ Γm ∪ Γp`, then `hAΓ`.
- `hCZcover`: every point of `CZ` is `γ t` with `t ∈ [0,1)`. Split into three cases.
- `hcov`/`hcovp` follow from `hNnhds`/`hNp`, using that `N \ (Γm ∪ Γp)` lies in
  `R ∪ (A∩N) ∪ (B∩N)` and that `Γ` is closed and misses `r`.

**N.**
- `Q := ψ.symm '' ([c−w, c] ×ℂ [y_lo, y_hi])`.
- `R'' := R \ ψ.symm '' ball (ψ p) (w/2)` is closed and lies in `W`.
- `normal_exists_closure_subset` gives an open `u` with `R'' ⊆ u` and `closure u ⊆ W`.
- `N := Q ∪ closure u`.

**L2 (corner facts, ~120 lines).**
- `Q ∩ {re < c} ⊆ Rect_0`.
- `Q ∩ CZ = Γm ∪ Γp` (by C3).
- No piece other than `Rect_0` meets `ψ.symm '' ball (ψ p) (ρ/2)`. This uses the given ball
  meeting no segment `n ≥ 1`, plus the choice of `J_0` near `q_0` with `σ > ρ`.
- Hence near a point of `Γp \ {p}`, `A ⊆` the `A`-half of `Rect_0`, which is at positive
  im-distance. This gives `hAΓ`, and `hBΓ` likewise.
- Points `c − t + i y` with `t ↓ 0` give `hΓmA`/`hΓpB`.
- `hNp` holds because `Q` contains `ball (ψ p) κ ∩ {re ≤ c}`.

**L10 (final, ~150 lines).** Wire everything together:

`anchored ray → L8 → pieces → flips → L6 → (A, B, W) → N → L1 → L0 → TubeData`

---------------------------------------------------------------------------------------------

## 7. Flags (skepticism)

1. **`RayBuild.lean:97-103, 118-129, 128-129`.** `tm`/`tp` are redundant (take `0`), and
   `sm`/`sp` are determined up to Tietze. Recommend `TubeSets` plus L0. Not wrong, only
   heavier than needed.
2. **`PolyRay.lean:229-235`, `Collapse.lean:431-436`.** These claim that orientation
   preservation makes half-rectangles glue. This is insufficient:
   - a rectangle reaching a junction contains points of the next segment;
   - a two-chart junction can be a cusp;
   - "i(b−a) points the same way" is only first-order.

   This design does not use orientation at all (flips instead). Recommend softening those
   docstrings.
3. **`RayCollar.lean:528` (`hA` quantifies over all γ).** This is fine but means no γ↔chart
   relation is available. The C1–C3 argument is what makes `Sm ∩ CZ ⊆ γ '' [0,ε]` true.
4. **One ε in `RayCollar`/`TubeData` (`RayCollar.lean:202`).** Not a problem: the corner box
   has asymmetric heights `u ε − y₀` and `y₀ − u (−ε)`.
5. **Anchored-ray inputs actually needed.**
   - `hadj`, `hfar`, and local finiteness of the segment family (for closedness of
     `⋃_{m∈S} seg m` for any `S`; this is the key input).
   - `R` closed.
   - Seg 0 is the leftward radius of length `σ`, in the ball where the half-disk model holds,
     with `σ > ρ`.
   - The ρ-ball misses all segments `n ≥ 1`.
   - `hshell` is **not** needed given local finiteness.
   - Please export `σ < r` (seg 0 inside the half-disk ball) and local finiteness as a
     `LocallyFinite` statement on `fun n => seg n`.
6. **No field is false.** The `R`-closedness and `hcovp` requirements are satisfiable with
   this construction.

---------------------------------------------------------------------------------------------

## 8. Lemma list with sizes

| id | statement (short) | uses | size |
|---|---|---|---|
| L0 | `nonempty_tubeData_of_tubeSets` | `Continuous.isClosedEmbedding`, `ContinuousMap.exists_restrict_eq`, `ContinuousOn.union_of_isClosed` | 100 |
| C1 | `injOn_Icc_symm_of_periodic` | `Function.Periodic` | 25 |
| C2 | `exists_gamma_vertical` | `halfdisk_end_eq`, `ContinuousOn.strictMonoOn_of_injOn_Icc'` | 120 |
| C3 | images of `γ '' Icc` in chart; opposite sides | `intermediate_value_uIcc` | 40 |
| L1 | `tubeSets_of_sides` | — | 150 |
| L2 | corner facts for `Q`, `Rect_0` | `exists_halfdisk_chart` outputs | 120 |
| L3 | radial monotonicity | `AnalyticAt.hasStrictDerivAt`, `hasStrictFDerivAt_iff_isLittleO`, `transition_analyticAt` | 140 (+30 for `T'≠0`) |
| L4 | `polar_side` | `Complex.continuousAt_arg`, `Complex.ext_norm_arg`, `Continuous.homeoOfEquivCompactToT2` | 220 |
| L5 | `sign_dichotomy` | `IsPreconnected` | 50 |
| L6 | `sidePartition_of_chain` | — | 80 |
| L7 | I1/I2 instances (convex halves, both-signs points) | `Convex.isPreconnected`, `PLSeg.splitL/R` | 200 |
| L8 | half-gap separation, per-junction choice, width choice | `IsCompact.exists_thickening_subset_open`, `exists_halfRect_width`, `metrizableSpaceMetric`, `LocallyFinite.isClosed_iUnion` | 260 |
| L9 | flips and side signs | `Nat.rec` | 60 |
| L10 | final wiring into `exists_end_collapse` | `exists_end_collapse_of_rayCollar`, `nonempty_rayCollar_of_tubeData` | 150 |

**Total ≈ 1750 lines.** Suggested files:
- `Fill/TubeSets.lean`: L0, L1.
- `Fill/PolarSide.lean`: L3, L4, L5 (pure ℂ plus generic).
- `Fill/TubeChain.lean`: L6–L9.
- `Fill/TubeCorner.lean`: C1–C3, L2.

L3, L4, L5, L6, L8a and L1 are independent of the ray and of each other, so they can be
parallelised across agents now.

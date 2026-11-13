# Comparator workspaces

One workspace per formalized result, each checked by
[comparator](https://github.com/leanprover/comparator) with the independent
nanoda kernel:

| workspace | theorem | proof in the library |
|-----------|---------|----------------------|
| `pick/` | `pick` | `LeanEval.Geometry.PicksTheorem.pick` (`JordanPick/PicksTheorem/EvalBridgeMain.lean`) |
| `jordan_curve/` | `jordan_curve` | `JordanCurve.jordan_curve` (`JordanPick/JordanCurve.lean`) |
| `rado_riemannSurface/` | `rado_riemannSurface` | `Rado.secondCountableTopology_of_riemannSurface` (`Rado/Surface/Assembly.lean`) |

`Challenge.lean` holds the statement exactly as lean-eval posed it.
`Solution.lean` restates it and delegates to the library, which each
workspace's `lakefile.toml` requires by path (`../..`). Every workspace pins
the same Lean toolchain and Mathlib revision as the root.

To check one locally, run `lake build && lake test` inside it. This needs
`comparator`, `lean4export`, `landrun` and `nanoda_bin` on `PATH`; see
`.github/workflows/comparator.yml` for the pinned versions.

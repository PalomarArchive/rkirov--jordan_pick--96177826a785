# `rado_riemannSurface`

Radó's theorem on Riemann surfaces

- Problem ID: `rado_riemannSurface`
- Test Problem: no
- Submitter: Junyan Xu
- Source: John Hamal Hubbard, *Teichmüller theory and applications to geometry, topology, and dynamics. Vol. 1*, §1.3.

## Workspace layout

This is a Comparator workspace, not a lean-eval submission. `Challenge.lean`
holds the problem statement exactly as lean-eval posed it. `Solution.lean`
restates it and proves it by delegating to the library in the root package,
which `lakefile.toml` requires by path (`../..`). There is no vendored copy of
the proof.

`lake build && lake test` builds both files and runs comparator (with the
nanoda kernel forced on) via `WorkspaceTest.lean` and `config.json`. The command
expects a `comparator` binary in `PATH`, or in the `COMPARATOR_BIN` environment
variable. CI runs this in `.github/workflows/comparator.yml`.

# Verification record

Lean 4.34.1 compiled this source release in a fresh project directory on 27 November 2026. All local and vendored build outputs were absent at the start. The machine reused the external mathlib checkout and cache at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The verifier ran `python3 verify.py --cache`, replayed **225 distinct shipped library modules** and audited **53 declarations** against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | File |
| --- | --- |
| Complete run, commands and exit | [Verifier transcript](recorded/transcript.log) |
| Toolchain and external cache request | [Lean version](recorded/toolchain.log) · [Cache](recorded/cache.log) |
| SHA-256 of 250 source and build inputs | [Input manifest](recorded/inputs.sha256) |
| Recompilation of every shipped module | [Build output](recorded/build.log) |
| Theorem types and transitive axioms | [Audit](recorded/audit.log) |
| Kernel replay of the package and its vendored dependencies | [Replay log](recorded/replay.log) |

From the root of the unpacked repository run

```sh
sha256sum -c SHA256SUMS
python3 verify.py --cache
```

The script writes its new logs to `verification/run/`. [CI workflow](../.github/workflows/verify.yml)

Two stock empty-environment checks passed. Each replays all declarations in the selected module and its transitive imports.

| Target | Reproduce | Evidence |
| --- | --- | --- |
| Canonical projection, trace and descent to the interval | `python3 verify.py --fresh-trace` | [Checker output](recorded/fresh-trace.log) · [Command and exit status](recorded/fresh-trace-status.json) |
| Classical interval half-space theorem | `python3 verify.py --fresh-main` | [Checker output](recorded/fresh-main.log) · [Command and exit status](recorded/fresh-main-status.json) |

After building, `lake env lean -j1 --run verification/tools/ReplayTargets.lean` performs a focused empty-environment check. Its six roots are the two interval conclusions, the almost-everywhere action formula, the exterior-disk trace, the canonical half-plane trace and the equality of projections. The driver follows dependencies through types and stored proof bodies, checks inductive families, constructors and recursors, and checks the three allowed axiom declarations against the pinned Init. Its command-line entry point uses Lean's module loader. [Checker source](tools/ReplayTargets.lean) · [Output](recorded/replay-targets.log) · [Command and status](recorded/replay-targets-status.json)

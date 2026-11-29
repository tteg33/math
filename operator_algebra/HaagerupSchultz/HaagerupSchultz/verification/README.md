# Verification record

Lean 4.34.1 compiled this source release in a fresh project directory on 27 November 2026. All local and vendored build outputs were absent at the start. The machine reused the external mathlib checkout and cache at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The verifier ran `python3 verify.py --cache`, replayed **51 distinct shipped library modules** and audited **35 declarations** against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | File |
| --- | --- |
| Complete run, commands and exit | [Verifier transcript](recorded/transcript.log) |
| Toolchain and external cache request | [Lean version](recorded/toolchain.log) · [Cache](recorded/cache.log) |
| SHA-256 of 60 source and build inputs | [Input manifest](recorded/inputs.sha256) |
| Recompilation of every shipped module | [Build output](recorded/build.log) |
| Theorem types and transitive axioms | [Audit](recorded/audit.log) |
| Kernel replay of the package and its vendored dependencies | [Replay log](recorded/replay.log) |

From the root of the unpacked repository run

```sh
sha256sum -c SHA256SUMS
python3 verify.py --cache
```

The script writes its new logs to `verification/run/`. [CI workflow](../.github/workflows/verify.yml)

The stock empty-environment replay of the whole companion and its transitive imports passed. Add `--fresh` to repeat it. [Checker output](recorded/fresh.log) · [Command and exit status](recorded/fresh-status.json)

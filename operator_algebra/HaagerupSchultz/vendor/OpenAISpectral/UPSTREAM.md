# Source provenance

The 6 Lean modules under `OAI/` come from the [openai/math source tree](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The [upstream Apache 2.0 licence](LICENSE) accompanies those sources. The [Lake configuration](lakefile.toml) lists the modules in this package.

The selection supplies the tracial-state and spectral definitions and the separating-vector argument used to pass to the strong operator topology. Each file is byte-identical to its upstream version except for the files below. For those files the declarations and proofs agree with upstream and the import lists are adjusted to use the required modules directly.

- [Spectral](OAI/Analysis/IrrationalRotation/Model/Spectral.lean)
- [TracialVectorSeparating](OAI/Analysis/IrrationalRotation/Operators/TracialVectorSeparating.lean)

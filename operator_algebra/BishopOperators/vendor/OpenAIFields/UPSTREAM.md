# Source provenance

The 77 Lean modules under `OAI/` come from the [openai/math source tree](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The [upstream Apache 2.0 licence](LICENSE) accompanies those sources. The [Lake configuration](lakefile.toml) lists the modules in this package.

The selection includes the measured rotation representation, its factor and trace theorems, measurable fields, operator logarithms and determinant definitions. Each file is byte-identical to its upstream version except for the files below. For those files the declarations and proofs agree with upstream and the import lists are adjusted to use the required modules directly.

- [BoundedLusinApproximation](OAI/Analysis/IrrationalRotation/Analysis/BoundedLusinApproximation.lean)
- [FieldKoopman](OAI/Analysis/IrrationalRotation/Analysis/FieldKoopman.lean)
- [FieldVectorState](OAI/Analysis/IrrationalRotation/Analysis/FieldVectorState.lean)
- [IndividualLusin](OAI/Analysis/IrrationalRotation/Analysis/IndividualLusin.lean)
- [ConcreteSpectral](OAI/Analysis/IrrationalRotation/Model/ConcreteSpectral.lean)
- [Spectral](OAI/Analysis/IrrationalRotation/Model/Spectral.lean)
- [FieldTraceCyclic](OAI/Analysis/IrrationalRotation/Operators/FieldTraceCyclic.lean)
- [FieldTraceFaithfulness](OAI/Analysis/IrrationalRotation/Operators/FieldTraceFaithfulness.lean)
- [TracialLogDerivative](OAI/Analysis/IrrationalRotation/Operators/TracialLogDerivative.lean)
- [TracialNormSquareDerivative](OAI/Analysis/IrrationalRotation/Operators/TracialNormSquareDerivative.lean)
- [TracialVectorSeparating](OAI/Analysis/IrrationalRotation/Operators/TracialVectorSeparating.lean)
- [InvertibleDeterminant](OAI/Analysis/IrrationalRotation/Spectral/InvertibleDeterminant.lean)

The six modules also shipped in the companion are byte-identical across the two vendor roots. The Bishop manifest selects the larger `OpenAIModel` source set. Two local excerpts retain their individual attribution and adaptation notes. [Vacuum trace](../../BishopOperators/Upstream/VacuumTrace.lean) · [Regularized log](../../BishopOperators/Upstream/RegularizedLog.lean)

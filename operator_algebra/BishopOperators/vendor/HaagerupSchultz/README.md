# Radial hyperinvariant subspaces in Lean

This is the operator-theory companion to the irrational Bishop formalization. It proves strong convergence of the normalized Gram logarithms of a bounded invertible operator in a concrete von Neumann algebra with a faithful tracial vector and its compatible tracial state. Two spectral cutoffs of a nonscalar limit give a closed, nonzero, proper subspace invariant under every bounded operator commuting with the original one. [Analytic argument](DISK_ARGUMENT.md)

For the Bishop lift, the downstream package proves nonscalarity for an invertible affine transform and identifies its canonical upper-half-plane projection by a separate argument. It uses the scalar spectral measure of the strong limit, continuity of the associated radial projections at atom-free thresholds, and stability of the logarithmic speed under similarity. The companion also treats the published Haagerup–Schultz route via Brown mass. The general equality between the trace of a radial projection and the Brown mass of its disk remains a separate theorem to formalize. [Comparison with the published theorem](REVIEW.md) · [Haagerup and Schultz, 2009](https://doi.org/10.1007/s10240-009-0018-7)

| Result | Lean source |
| --- | --- |
| Definition, closedness and ambient hyperinvariance of the radial space | [Radial vectors](HaagerupSchultz/Radial.lean) · [Projection](HaagerupSchultz/Projection.lean) |
| Logarithmic displacement of powers and their strong limit | [Operator-log derivative](HaagerupSchultz/LogResolventDerivative.lean) · [Displacement inequality](HaagerupSchultz/DiskDimensionDisplacement.lean) · [Convergence theorem](HaagerupSchultz/LogPowerConvergence.lean) |
| A nonscalar limit yields a nontrivial radial subspace | [Continuous functional calculus and cutoffs](HaagerupSchultz/DiskDimensionCutoff.lean) · [Threshold theorem](HaagerupSchultz/DiskDimensionThreshold.lean) |
| Polynomial determinant lower bound used to prove nonscalarity | [Roots of Xⁿ+1](HaagerupSchultz/ShiftedRoots.lean) · [Exponential growth](HaagerupSchultz/PolynomialGain.lean) |
| Uniqueness from the logarithmic potential | [Disk-mass recovery](HaagerupSchultz/PotentialUniquenessBalls.lean) · [Uniqueness theorem](HaagerupSchultz/PotentialUniqueness.lean) |
| Disk trace comparison and prescribed cuts | [One-sided trace estimate](HaagerupSchultz/DiskDimensionTrace.lean) · [Conditional disk identity](HaagerupSchultz/RadialCut.lean) · [Upper half-plane mass](HaagerupSchultz/UpperHalfPlane.lean) |
| Identifying a specified projection | [Vacuum spectral law and radial trace](HaagerupSchultz/VacuumSpectralCut.lean) · [Projection convergence](HaagerupSchultz/RadialCutConvergence.lean) · [Similarity and drift](HaagerupSchultz/SimilarityDrift.lean) · [Energy rigidity](HaagerupSchultz/StopLossRigidity.lean) |
| Reproduction | [Axiom audit](Audit.lean) · [Verification logs](verification/README.md) · [Bundled dependency provenance](vendor/OpenAISpectral/UPSTREAM.md) |

From the repository root, with Git, curl, elan and Python 3.11 or later installed, run

```sh
python3 verify.py --cache
```

Lean 4.34.1 and the mathlib commit are pinned. The command builds the development, audits the named theorems and replays all shipped modules in Lean's kernel. The additional `--fresh` option requests a replay of the whole transitive import closure in an empty environment. [GitHub Actions workflow](.github/workflows/verify.yml)

# Hyperinvariant subspaces for irrational Bishop operators

For every irrational real number `a`, the classical Bishop operator on complex Lebesgue L² of [0,1) has a closed hyperinvariant subspace of infinite dimension and infinite codimension. The operator acts almost everywhere by

$$
(T_a f)(x)=x f(\{x+a\}).
$$

The Lean theorem assumes only `Irrational a`. Its nonzero, proper subspace is invariant under every bounded complex-linear operator on this L² space commuting with the Bishop operator. [Interval theorem](BishopOperators/IrrationalInterval.lean) · [Operator definition and almost-everywhere formula](BishopOperators/IntervalModel.lean)

For the phase lift, Lean also identifies a specific projection. Take the closed span of the radial spaces for all closed disks contained in the open upper half-plane. Its orthogonal projection equals the radial projection for the disk centered at \(2i\) with radius \(\sqrt{4+e^{-2}}\). Its normalized trace in the irrational rotation factor is exactly \(1/2\). Almost every phase fibre of this projection gives a hyperinvariant half-space for the original Bishop operator. [Projection equality and trace](BishopOperators/BishopUpperHalfPlane.lean) · [Descent from this projection to the interval](BishopOperators/BishopUpperHalfPlaneDescent.lean)

**Read the manuscript** in [PDF](manuscript/Classical_Bishop_Lift_and_Descent_Draft.pdf) or [TeX](manuscript/Classical_Bishop_Lift_and_Descent_Draft.tex). The [review guide](REVIEW.md) connects its statements to the Lean results and identifies the scope of the published Haagerup–Schultz input in the manuscript.

| Question | Where to inspect the proof |
| --- | --- |
| What exactly does Lean prove? | [Full commutant and half-space formulations on the interval](BishopOperators/IrrationalInterval.lean) · [Circle theorem](BishopOperators/IrrationalMain.lean) |
| Why is the phase-lift algebra a finite factor, and which trace does it use? | [Fourier transform and vacuum](BishopOperators/FourierModel.lean) · [Full measurable algebra](BishopOperators/GeneratorDensity.lean) · [Irrational factor theorem](BishopOperators/IrrationalFactor.lean) |
| What is the Brown measure? | [Canonical vacuum trace and the uniform-circle law](BishopOperators/BrownRotationConcrete.lean) · [Exact shifted determinant](BishopOperators/BrownRotationIrrational.lean) |
| Why must a nontrivial radial projection exist? | [Logarithmic growth limit and spectral cutoffs](vendor/HaagerupSchultz/DISK_ARGUMENT.md) · [Polynomial lower bound](vendor/HaagerupSchultz/HaagerupSchultz/PolynomialGain.lean) · [Determinant upper bound](BishopOperators/DiskPowerUpper.lean) · [Nonscalarity](BishopOperators/DiskPowerNonscalar.lean) |
| Which projection realizes the upper semicircle's Brown mass? | [Trace of exterior disks](BishopOperators/BishopExteriorDisk.lean) · [Limit of the half-disk projections](BishopOperators/BishopFlattenedDisk.lean) · [Containment of every interior disk](BishopOperators/BishopUpperHalfPlaneReduction.lean) · [Canonical projection](BishopOperators/BishopUpperHalfPlane.lean) |
| How does the subspace descend to the original operator? | [Almost-everywhere ambient commutant](BishopOperators/PhaseDescent.lean) · [Irrational phase covariance](BishopOperators/LocalSpectrumDescent.lean) · [Infinite rank and corank](BishopOperators/LocalSpectrumHalfSpace.lean) |
| Where are the earlier results? | [Rational case](BishopOperators/RationalClassical.lean) · [Explicit continued-fraction example](BishopOperators/CyclicExample.lean) |
| How can I verify this independently? | [Theorem types and axiom audit](Audit.lean) · [Recorded verification](verification/README.md) · [Source provenance](vendor/OpenAIFields/UPSTREAM.md) |

## Reproduce

With Git, curl, elan and Python 3.11 or later installed, unpack the repository, enter its root and run

```sh
python3 verify.py --cache
```

This builds the Lean sources, checks the axiom dependencies of the audited declarations and kernel-replays every shipped module. For the literal interval theorem and its entire transitive import closure, an additional empty-environment kernel replay is available through `python3 verify.py --fresh-main`. Use `--fresh-trace` for the corresponding check of the canonical upper-half-plane theorem. The [focused replay](verification/README.md) checks the proof dependencies of both interval formulations, the action formula, the exterior-disk trace, the half-plane trace and the projection equality. The package pins Lean 4.34.1 and mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` and includes its Haagerup–Schultz companion as a local dependency. [GitHub Actions workflow](.github/workflows/verify.yml)

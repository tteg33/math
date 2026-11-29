import BishopOperators.BrownRotation
import HaagerupSchultz.ContinuityDisk

/-!
# The Bishop reduction on a disk with null boundary

For the Brown measure of the canonical lift we can select a translated disk
of strictly intermediate mass whose boundary circle is null. The disk trace
identity is needed only at disks satisfying these conditions.
-/

noncomputable section

open MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal NNReal HaagerupSchultz

namespace BishopOperators

/-- The Brown measure of the Bishop lift has a positive-radius continuity
disk with strictly intermediate mass. -/
theorem bishop_brown_continuity_disk (α : UnitAddCircle)
    (τ : TracialState (rotationAlgebra α)) (μ : Measure ℂ)
    (hv : ∀ A : rotationAlgebra α, τ A = vectorTrace phaseVacuum A)
    (hμ : IsBrownMeasure τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ) :
    ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ 0 < μ (Metric.closedBall z (r : ℝ)) ∧
      μ (Metric.closedBall z (r : ℝ)) < 1 ∧ μ (Metric.sphere z (r : ℝ)) = 0 := by
  let : IsProbabilityMeasure μ := hμ.1
  exact exists_continuity_disk μ (bishop_brown_nontrivial_support α τ μ hv hμ)

/-- The translated-disk trace formula on null-boundary disks of intermediate
Brown mass gives a hyperinvariant half-space for the original Bishop operator. -/
theorem bishop_halfSpace_of_model_and_continuity_disk_traces (α : UnitAddCircle)
    (hmodel : IsTypeII1FactorWithVector (rotationAlgebra α) phaseVacuum)
    (μ : Measure ℂ)
    (hμ : IsBrownMeasure (rotationTrace α hmodel.2.2)
      (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (hdisks : ∀ (z : ℂ) (r : ℝ≥0), 0 < r → 0 < μ (Metric.closedBall z (r : ℝ)) →
      μ (Metric.closedBall z (r : ℝ)) < 1 → μ (Metric.sphere z (r : ℝ)) = 0 →
      projectionTrace (rotationTrace α hmodel.2.2) (radialProjection (phaseLift_bishop_mem α) z r) =
        μ (Metric.closedBall z (r : ℝ))) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  let τ := rotationTrace α hmodel.2.2
  obtain ⟨z, r, hr, hpos, hlt, hnull⟩ := bishop_brown_continuity_disk α τ μ (fun _ => rfl) hμ
  have htrace := hdisks z r hr hpos hlt hnull
  exact bishop_halfSpace_of_radialProjection_intermediate α hmodel z r
    (htrace.symm ▸ hpos) (htrace.symm ▸ hlt)

end BishopOperators

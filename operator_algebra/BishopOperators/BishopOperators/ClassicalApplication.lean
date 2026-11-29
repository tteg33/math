import BishopOperators.VacuumGauge
import BishopOperators.CoefficientAlgebra
import BishopOperators.RadialApplication

/-! The disk-trace route for the actual classical generators and the vacuum state. -/

noncomputable section

namespace BishopOperators

open MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal HaagerupSchultz

/-- Agreement with the vacuum state on continuous interval coefficients is
sufficient to prove strict positivity of the determinant of the classical lift. -/
theorem bishop_positive_determinant_of_vacuum (α : UnitAddCircle)
    (τ : TracialState (rotationAlgebra α))
    (hvac : ∀ g : C(unitInterval, ℂ), τ (intervalRepresentation α g) =
      vectorTrace phaseVacuum (intervalRepresentation α g)) :
    0 < fugledeKadisonDeterminant τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) := by
  unfold fugledeKadisonDeterminant
  simpa only [bishop_regularizedTrace_of_vacuum α τ hvac] using regularized_weight_pos

/-- A half-space in the original L² representation. Each analytic hypothesis
concerns the same explicit rotation algebra, its normalized trace, and the same lift. -/
theorem bishop_halfSpace_of_vacuum_and_disk_traces (α : UnitAddCircle)
    (hfactor : Phase.ScalarCentre (rotationAlgebra α))
    (hdiff : IsDiffuseVonNeumannAlgebra (rotationAlgebra α))
    (τ : TracialState (rotationAlgebra α)) (μ : Measure ℂ)
    (hvac : ∀ g : C(unitInterval, ℂ), τ (intervalRepresentation α g) =
      vectorTrace phaseVacuum (intervalRepresentation α g))
    (hμ : IsBrownMeasure τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (hrot : RotationInvariant μ)
    (hdisks : HasRadialTraceOnUpperDisks (phaseLift_bishop_mem α) μ (projectionTrace τ)) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K :=
  bishop_halfSpace_of_radial_trace α hfactor hdiff τ μ hμ hrot
    (bishop_positive_determinant_of_vacuum α τ hvac) hdisks

/-- The version using the single concrete finite-factor statement of the draft.
The normalized trace below is built from the specified vacuum vector. -/
theorem bishop_halfSpace_of_factor_and_disk_traces (α : UnitAddCircle)
    (hmodel : IsTypeII1FactorWithVector (rotationAlgebra α) phaseVacuum)
    (μ : Measure ℂ) (hμ : IsBrownMeasure (rotationTrace α hmodel.2.2)
      (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (hrot : RotationInvariant μ)
    (hdisks : HasRadialTraceOnUpperDisks (phaseLift_bishop_mem α) μ
      (projectionTrace (rotationTrace α hmodel.2.2))) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  have hcentre : Phase.ScalarCentre (rotationAlgebra α) := by
    intro A hA hAc
    apply hmodel.1.2 A hA
    intro B hB
    exact (show Commute B A from VonNeumannAlgebra.mem_commutant_iff.mp hAc B hB).symm
  exact bishop_halfSpace_of_vacuum_and_disk_traces α hcentre hmodel.2.1
    (rotationTrace α hmodel.2.2) μ (fun _ => rfl) hμ hrot hdisks

/-- The final disk-trace reduction. Rotational invariance of the Brown measure
is derived from the concrete gauge action and uniqueness from the potential. -/
theorem bishop_halfSpace_of_model_and_disk_trace (α : UnitAddCircle)
    (hmodel : IsTypeII1FactorWithVector (rotationAlgebra α) phaseVacuum)
    (μ : Measure ℂ)
    (hμ : IsBrownMeasure (rotationTrace α hmodel.2.2)
      (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (huniq : DeterminedByPotential μ)
    (hdisks : HasRadialTraceOnUpperDisks (phaseLift_bishop_mem α) μ
      (projectionTrace (rotationTrace α hmodel.2.2))) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K :=
  bishop_halfSpace_of_factor_and_disk_traces α hmodel μ hμ
    (bishop_rotationInvariant_of_vacuum α (rotationTrace α hmodel.2.2) μ
      (fun _ => rfl) hμ huniq) hdisks

end BishopOperators

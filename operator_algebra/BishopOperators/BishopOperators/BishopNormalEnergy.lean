import BishopOperators.BishopNormalVacuum
import BishopOperators.BishopApproxEnergy

/-! Sharp upper bound for the tracial logarithmic energy of every exterior
translate of the classical irrational Bishop lift. -/

open MeasureTheory Filter HaagerupSchultz OAI.Invariant233
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

/-- The second moment of the logarithmic drift is bounded by the second
moment of the scalar radial logarithm under the angular Brown measure. -/
theorem bishop_exterior_drift_secondMoment_le (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hτ : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a)
    (z : ℂ) (hz : 1 < ‖z‖) {v : LiftedClassicalSpace}
    (hv : Tendsto (fun n => normalizedLogPower
      (z • (1 : PhaseOperator) - phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate)
      n phaseVacuum) atTop (𝓝 v)) :
    ‖v‖ ^ 2 ≤ ∫ w, (Real.log ‖z - w‖) ^ 2 ∂angularProbability (Real.exp (-1)) := by
  let : Nontrivial LiftedClassicalSpace := (irrational_rotation_factor θ hθ).1.1
  have he := normal_shift_vacuum_energy (θ : UnitAddCircle) (Real.exp_pos (-1)).le z
    ((Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)).trans_lt hz)
  rw [← he]
  simp only [Algebra.algebraMap_eq_smul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (bishop_exterior_drift_norm_le_normal θ hθ τ hτ z hz hv) 2

end BishopOperators

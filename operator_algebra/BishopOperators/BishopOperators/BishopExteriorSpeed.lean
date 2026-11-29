import BishopOperators.BishopExteriorDisk
import BishopOperators.BishopFlatteningFamily

/-! The speed of each exterior translate equals the one-step logarithmic
energy of its normal model. This identifies the limiting position of radial
projections under the flattening similarities. -/

open MeasureTheory Filter HaagerupSchultz
open scoped Topology ENNReal

namespace BishopOperators

set_option maxHeartbeats 1000000 in
theorem bishop_exterior_speed_eq (θ : ℝ) (hθ : Irrational θ) (z : ℂ) (hz : 1 < ‖z‖)
    (L : PhaseOperator) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower
      (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate - z • (1:PhaseOperator)) n x)
      atTop (𝓝 (L x))) {C : ℝ}
    (hC : ∀ n, ‖normalizedLogPower
      (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate - z • (1:PhaseOperator)) n‖ ≤ C) :
    ‖L phaseVacuum‖^2 =
      ‖normalizedLogPower (normalBishopLift (θ : UnitAddCircle) - z • (1:PhaseOperator)) 1 phaseVacuum‖^2 := by
  let : Nontrivial LiftedClassicalSpace := (irrational_rotation_factor θ hθ).1.1
  let R := Real.exp (-1)
  have hRz := (Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)).trans_lt hz
  have h := bishop_exterior_logLaw θ hθ z hz L hL
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hconv)
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hC)
  have he := integral_sq_vacuumSpectralMeasure phaseVacuum L hL
  rw [h, integral_map (by fun_prop : AEMeasurable (fun w : ℂ => Real.log ‖w-z‖) (angularProbability R))
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) _)] at he
  have hn := normal_shift_vacuum_energy (θ : UnitAddCircle) (Real.exp_pos (-1)).le z hRz
  rw [show normalBishopLift (θ : UnitAddCircle) - z • (1:PhaseOperator) =
    -(algebraMap ℂ PhaseOperator z - (R:ℂ) • phaseLift (rotate (θ : UnitAddCircle)) phaseCoordinate)
      by rw [neg_sub,Algebra.algebraMap_eq_smul_one]; rfl, normalizedLogPower_neg]
  exact he.symm.trans (by simpa only [norm_sub_rev z] using hn.symm)

end BishopOperators

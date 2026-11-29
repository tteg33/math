import BishopOperators.BishopNormalLaw
import BishopOperators.AngularDiskBoundary

/-! The vacuum growth law of the normal exterior translate has no atoms at
any logarithmic radial threshold. -/

open MeasureTheory HaagerupSchultz
open scoped ENNReal Topology

namespace BishopOperators

theorem normal_shift_vacuum_noAtom (a : UnitAddCircle) {R : ℝ} (hR : 0 < R)
    (z : ℂ) (hz : R < ‖z‖) (t : ℝ) [Nontrivial LiftedClassicalSpace] :
    let S := (R : ℂ) • phaseLift (rotate a) phaseCoordinate - z • (1 : PhaseOperator)
    vacuumSpectralMeasure phaseVacuum (normalizedLogPower S 1) (normalizedLogPower_selfAdjoint S 1) {t} = 0 := by
  dsimp only
  rw [normal_shift_vacuum_law a hR.le z hz, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  change angularProbability R {w | Real.log ‖z-w‖ = t} = 0
  simp_rw [norm_sub_rev z]
  have h := angularProbability_logDistance_eq R hR z (Real.exp t) (Real.exp_pos _)
  rw [Real.log_exp] at h
  exact h.trans (angularProbability_exteriorSphere_null hR (norm_pos_iff.mp (hR.trans hz)) _)

end BishopOperators

import BishopOperators.BrownRotationHalfDisk

/-! The distribution of logarithmic distance from id on the Brown circle
assigns zero mass to the diameter endpoints and one half to the lower
distance half-line. -/

noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace BishopOperators

/-- At a positive radius, a logarithmic distance event is the corresponding
disk up to the single point where the distance vanishes. -/
theorem angularProbability_logDistance_le (R : ℝ) (hR : 0 < R) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    angularProbability R {w | Real.log ‖w-z‖ ≤ Real.log r} =
      angularProbability R (Metric.closedBall z r) := by
  apply measure_congr
  have hne : ∀ᵐ w ∂angularProbability R, w ≠ z := by
    simpa [ae_iff] using angularProbability_singleton R hR.ne' z
  filter_upwards [hne] with w hw
  apply propext
  exact (Real.log_le_log_iff (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) hr).trans
    (by rw [Metric.mem_closedBall, Complex.dist_eq])

theorem angularProbability_logDistance_eq (R : ℝ) (hR : 0 < R) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    angularProbability R {w | Real.log ‖w-z‖ = Real.log r} =
      angularProbability R (Metric.sphere z r) := by
  apply measure_congr
  have hne : ∀ᵐ w ∂angularProbability R, w ≠ z := by
    simpa [ae_iff] using angularProbability_singleton R hR.ne' z
  filter_upwards [hne] with w hw
  apply propext
  rw [Metric.mem_sphere, Complex.dist_eq]
  exact ⟨Real.log_injOn_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) hr, congrArg Real.log⟩

/-- Exact logarithmic distribution for the prescribed half-mass disk. -/
theorem angularProbability_logDistance_halfMass (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    let r := √(d^2 + R^2)
    let z := (d : ℂ)*Complex.I
    angularProbability R {w | Real.log ‖w-z‖ ≤ Real.log r} = 1/2 ∧
      angularProbability R {w | Real.log ‖w-z‖ = Real.log r} = 0 := by
  dsimp
  rw [angularProbability_logDistance_le _ hR _ _ (by positivity),
    angularProbability_logDistance_eq _ hR _ _ (by positivity)]
  exact ⟨angularProbability_halfMassDisk R d hR hd, angularProbability_halfMassDisk_boundary R d hR hd⟩

/-- The same two values stated directly for the pushforward measure on ℝ. -/
theorem angularProbability_map_logDistance_halfMass (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    let r := √(d^2 + R^2)
    let μ := (angularProbability R).map (fun w : ℂ => Real.log ‖w-(d:ℂ)*Complex.I‖)
    μ (Iic (Real.log r)) = 1/2 ∧ μ {Real.log r} = 0 := by
  dsimp
  have h := angularProbability_logDistance_halfMass R d hR hd
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  exact h

end BishopOperators

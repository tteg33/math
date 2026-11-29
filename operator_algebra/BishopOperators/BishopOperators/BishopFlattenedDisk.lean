import BishopOperators.BishopProjectionLimit
import BishopOperators.BishopExteriorSpeed
import BishopOperators.BishopNormalLaw
import HaagerupSchultz.NormalHalfPlane

/-! The actual projections of exterior disks converge strongly along the fixed
normal approximation of the irrational Bishop lift. -/

open Set Filter MeasureTheory HaagerupSchultz
open scoped ENNReal NNReal Topology

namespace BishopOperators

set_option maxHeartbeats 1200000 in
/-- Every positive-radius disk with exterior center has strong convergence of
its canonical radial projections under the fixed family of similarities. -/
theorem bishop_exterior_radialProjection_tendsto (θ : ℝ) (hθ : Irrational θ) (z : ℂ)
    (hz : 1 < ‖z‖) (r : ℝ≥0) (hr : 0 < r) :
    ∀ x, Tendsto (fun j => (radialProjection (flattenedBishop θ hθ j).property z r : PhaseOperator) x)
      atTop (𝓝 ((radialProjection (normalBishopElement (θ : UnitAddCircle)).property z r : PhaseOperator) x)) := by
  let α : UnitAddCircle := θ
  let R := Real.exp (-1)
  let : Nontrivial LiftedClassicalSpace := (irrational_rotation_factor θ hθ).1.1
  have hr' : 0 < (r : ℝ) := hr
  have hRz : R < ‖z‖ := (Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)).trans_lt hz
  let V := normalBishopLift α - z • (1 : PhaseOperator)
  have hlaw : vacuumSpectralMeasure phaseVacuum (normalizedLogPower V 1)
      (normalizedLogPower_selfAdjoint V 1) = (angularProbability R).map (fun w => Real.log ‖w-z‖) := by
    simpa only [V, normalBishopLift, R, norm_sub_rev z] using normal_shift_vacuum_law α (Real.exp_pos (-1)).le z hRz
  have hno : vacuumSpectralMeasure phaseVacuum (normalizedLogPower V 1)
      (normalizedLogPower_selfAdjoint V 1) {Real.log (r:ℝ)} = 0 := by
    rw [hlaw, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hzn : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz).ne'
    exact (angularProbability_logDistance_eq R (Real.exp_pos _) z r hr').trans
      (angularProbability_exteriorSphere_null (Real.exp_pos _) hzn r)
  have h := bishop_flattened_radialProjection_tendsto θ hθ z hz (Real.log (r:ℝ))
    (fun L hL hc ⟨_, hC⟩ => bishop_exterior_speed_eq θ hθ z hz L hL hc hC) hno
  have hR : (⟨Real.exp (Real.log (r:ℝ)), (Real.exp_pos _).le⟩ : ℝ≥0) = r :=
    Subtype.ext (Real.exp_log hr')
  change ∀ x, Tendsto (fun j => (radialSubmodule ((flattenedBishop θ hθ j : PhaseOperator) -
    algebraMap ℂ _ z) r).starProjection x) atTop
    (𝓝 ((radialSubmodule ((normalBishopElement α : PhaseOperator) - algebraMap ℂ _ z) r).starProjection x))
  rw [normalBishopElement_val, Algebra.algebraMap_eq_smul_one]
  simpa only [radialAtLog, hR] using h

/-- The sequence of projections for the disk used in the upper-half-plane
compression converges strongly to the corresponding normal projection. -/
theorem bishop_halfDisk_projections_tendsto (θ : ℝ) (hθ : Irrational θ) :
    ∀ x, Tendsto (fun j => (radialProjection (flattenedBishop θ hθ j).property (2*Complex.I)
      (normalHalfRadius (Real.exp (-1))) : PhaseOperator) x) atTop
      (𝓝 ((radialProjection (normalBishopElement (θ : UnitAddCircle)).property (2*Complex.I)
        (normalHalfRadius (Real.exp (-1))) : PhaseOperator) x)) := by
  apply bishop_exterior_radialProjection_tendsto θ hθ
  · norm_num [norm_mul]
  · change 0 < Real.sqrt (4 + (Real.exp (-1))^2)
    positivity

end BishopOperators

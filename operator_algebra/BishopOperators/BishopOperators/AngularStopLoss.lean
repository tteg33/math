import BishopOperators.BrownRotationCircle
import Mathlib.MeasureTheory.Integral.Prod

/-! Swapping the two circle averages in the logarithmic potential, including
intersecting circles. The logarithmic singularity is integrated in one
variable and bounded uniformly in the other by Jensen's formula. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace BishopOperators

theorem integrable_angular_log_norm_sub {R : ℝ} (z : ℂ) :
    Integrable (fun w : ℂ => log ‖w-z‖) (angularProbability R) := by
  apply Integrable.smul_measure _ (by simp [Real.pi_pos])
  apply (integrable_map_measure (by fun_prop : Measurable (fun w : ℂ => log ‖w-z‖)).aestronglyMeasurable
    (continuous_circleMap 0 R).measurable.aemeasurable).2
  exact (circleIntegrable_log_norm_sub_const (a := z) (c := 0) R).1

theorem integral_angular_log_norm_sub {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ∫ w, log ‖w-z‖ ∂angularProbability R = log (max R ‖z‖) := by
  rw [angularProbability_integral R _ (by fun_prop),
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne', zero_sub, norm_neg,
    Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _)),
    ← Real.log_mul hR.ne' (zero_lt_one.trans_le (le_max_left _ _)).ne',
    mul_max_of_nonneg _ _ hR.le, mul_one, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

/-- The two orders of circular averaging give the same truncated logarithmic
potential for any two positive radii and any translation. -/
theorem angular_log_max_swap {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (z : ℂ) :
    ∫ v, log (max R ‖z+v‖) ∂angularProbability r =
    ∫ w, log (max r ‖w-z‖) ∂angularProbability R := by
  let F : ℂ → ℂ → ℝ := fun v w => log ‖w-(z+v)‖
  let K := log (max 1 (R + (‖z‖ + r)))
  have hK : 0 ≤ K := Real.log_nonneg (le_max_left _ _)
  have hM : Measurable (Function.uncurry F) := by dsimp [F, Function.uncurry]; fun_prop
  have hI (v : ℂ) : Integrable (F v) (angularProbability R) := integrable_angular_log_norm_sub _
  have hB (v : ℂ) (hv : v ∈ Metric.sphere 0 r) :
      ∀ᵐ w ∂angularProbability R, F v w ≤ K := by
    filter_upwards [angularProbability_sphere_ae R hR.le] with w hw
    by_cases he : w = z+v
    · simpa [F, he] using hK
    · apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr he))
      exact (norm_sub_le w (z+v)).trans <| (show ‖w‖ + ‖z+v‖ ≤ ‖w‖ + (‖z‖+‖v‖) by gcongr; exact norm_add_le z v).trans <| by
        rw [mem_sphere_zero_iff_norm.mp hw, mem_sphere_zero_iff_norm.mp hv]
        exact le_max_right _ _
  have hInt : Integrable (Function.uncurry F) ((angularProbability r).prod (angularProbability R)) := by
    apply (integrable_prod_iff hM.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hI, ?_⟩
    apply Integrable.mono' (integrable_const (2*K-log R))
      hM.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [angularProbability_sphere_ae r hr.le] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      _ ≤ ∫ w, 2*K - F v w ∂angularProbability R := by
        apply integral_mono_ae (hI v).norm ((integrable_const _).sub (hI v))
        filter_upwards [hB v hv] with w hw
        change ‖F v w‖ ≤ 2*K - F v w
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      _ = 2*K - log (max R ‖z+v‖) := by
        rw [integral_sub (integrable_const _) (hI v), integral_const, probReal_univ, one_smul]
        rw [show (∫ w, F v w ∂angularProbability R) = _ from integral_angular_log_norm_sub hR (z+v)]
      _ ≤ _ := by linarith [Real.log_le_log hR (le_max_left R ‖z+v‖)]
  calc
    _ = ∫ v, ∫ w, F v w ∂angularProbability R ∂angularProbability r := by
      exact integral_congr_ae (Eventually.of_forall fun v => (integral_angular_log_norm_sub hR (z+v)).symm)
    _ = ∫ w, ∫ v, F v w ∂angularProbability r ∂angularProbability R := integral_integral_swap hInt
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      rw [← integral_angular_log_norm_sub hr (w-z)]
      congr 1
      funext v
      dsimp [F]
      rw [show w-(z+v) = (w-z)-v by ring, norm_sub_rev]

/-- Cutting a circle potential at a positive radius gives the stop-loss
transform of its logarithm. The point at the center has zero angular mass. -/
theorem angular_stopLoss_eq {R : ℝ} (hR : 0 < R) (z : ℂ) (t : ℝ) :
    ∫ w, max (log ‖w-z‖ - t) 0 ∂angularProbability R =
      (∫ v, log (max R ‖z+v‖) ∂angularProbability (exp t)) - t := by
  rw [angular_log_max_swap hR (Real.exp_pos t) z]
  have hne : ∀ᵐ w ∂angularProbability R, w ≠ z := by
    simpa [ae_iff] using angularProbability_singleton R hR.ne' z
  have hlog : ∀ᵐ w ∂angularProbability R, log (max (exp t) ‖w-z‖) = max t (log ‖w-z‖) := by
    filter_upwards [hne] with w hw
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    by_cases h : exp t ≤ ‖w-z‖
    · rw [max_eq_right h, max_eq_right ((Real.le_log_iff_exp_le hp).2 h)]
    · rw [max_eq_left (le_of_not_ge h), Real.log_exp,
        max_eq_left ((Real.log_le_iff_le_exp hp).2 (le_of_not_ge h))]
  rw [integral_congr_ae hlog]
  have hi : Integrable (fun w : ℂ => max t (log ‖w-z‖)) (angularProbability R) :=
    (integrable_const t).sup (integrable_angular_log_norm_sub z)
  calc
    _ = ∫ w, max t (log ‖w-z‖) - t ∂angularProbability R := by
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      rw [← max_sub_sub_right, sub_self, max_comm]
    _ = _ := by rw [integral_sub hi (integrable_const t)]; simp

end BishopOperators

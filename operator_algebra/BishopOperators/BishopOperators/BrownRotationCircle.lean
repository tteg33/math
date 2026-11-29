import BishopOperators.BrownRotationDeterminant
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-!
# The candidate Brown measure for the irrational Bishop lift

The normalized angular measure on the circle of radius exp(-1) has exactly the
potential predicted by the shifted determinant formula. The scalar calculation
includes points on the circle, where the logarithmic kernel has a singularity.
-/

noncomputable section

open MeasureTheory Set Real Filter HaagerupSchultz OAI.Invariant233
open scoped ENNReal Topology

namespace BishopOperators

/-- Uniform angular probability on the circle of radius `R` centered at zero. -/
def angularProbability (R : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ •
    (volume.restrict (Ioc (0 : ℝ) (2 * π))).map (circleMap 0 R)

private theorem measurable_angular_map (R : ℝ) : Measurable (circleMap 0 R) :=
  (continuous_circleMap _ _).measurable

instance angularProbability_isProbabilityMeasure (R : ℝ) : IsProbabilityMeasure (angularProbability R) := by
  constructor
  simp only [angularProbability, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_angular_map R) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

theorem angularProbability_sphere_ae (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ w ∂angularProbability R, w ∈ Metric.sphere 0 R := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff (measurable_angular_map R).aemeasurable Metric.isClosed_sphere.measurableSet).2
  exact Eventually.of_forall (circleMap_mem_sphere 0 hR)

theorem angularProbability_compactSupport (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (angularProbability R).support :=
  (isCompact_sphere (0 : ℂ) R).of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed Metric.isClosed_sphere (angularProbability_sphere_ae R hR))

theorem angularProbability_singleton (R : ℝ) (hR : R ≠ 0) (z : ℂ) :
    angularProbability R {z} = 0 := by
  rw [angularProbability, Measure.smul_apply, Measure.map_apply (measurable_angular_map R)
    (measurableSet_singleton z)]
  have hz : (volume : Measure ℝ) (circleMap 0 R ⁻¹' {z}) = 0 :=
    ((countable_singleton z).preimage_circleMap 0 hR).measure_zero _
  simp [Measure.restrict_apply ((measurable_angular_map R) (measurableSet_singleton _)),
    measure_mono_null (inter_subset_left : circleMap 0 R ⁻¹' {z} ∩ _ ⊆ _) hz]

theorem angularProbability_integral (R : ℝ) (f : ℂ → ℝ) (hf : Measurable f) :
    ∫ w, f w ∂angularProbability R = circleAverage f 0 R := by
  rw [angularProbability, integral_smul_measure, integral_map (measurable_angular_map R).aemeasurable
    hf.aestronglyMeasurable, circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos.le]

theorem angularProbability_potential (R : ℝ) (hR : 0 < R) (z : ℂ) :
    potentialAt (angularProbability R) z = ENNReal.ofReal (max R ‖z‖) := by
  have hf : Measurable (fun w : ℂ => ‖w - z‖) := (measurable_id.sub measurable_const).norm
  have hpos : ∀ᵐ w ∂angularProbability R, 0 < ‖w - z‖ := by
    have hne : ∀ᵐ w ∂angularProbability R, w ≠ z := by
      simpa [ae_iff] using angularProbability_singleton R hR.ne' z
    exact hne.mono fun _ hz => norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hb : ∀ᵐ w ∂angularProbability R, ‖w - z‖ ≤ R + ‖z‖ := by
    filter_upwards [angularProbability_sphere_ae R hR.le] with w hw
    exact (norm_sub_le w z).trans_eq (by simp [mem_sphere_zero_iff_norm.mp hw])
  have hi : Integrable (fun w : ℂ => log ‖w - z‖) (angularProbability R) := by
    apply Integrable.smul_measure _ (by simp [Real.pi_pos])
    apply (integrable_map_measure hf.log.aestronglyMeasurable (measurable_angular_map R).aemeasurable).2
    exact (circleIntegrable_log_norm_sub_const (a := z) (c := 0) R).1
  rw [potentialAt, regularized_geometric_mean_eq (angularProbability R) _ hf hpos
    hb hi, angularProbability_integral R _ hf.log,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne',
    zero_sub, norm_neg, Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _)),
    Real.exp_add, Real.exp_log hR, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _)),
    mul_max_of_nonneg _ _ hR.le, mul_one, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

/-- The shifted determinant identity suffices to construct the Brown measure
with an explicit probability, compact support, and no potential-uniqueness axiom. -/
theorem angularProbability_isBrownMeasure_iff {A : Type*} [CStarAlgebra A]
    (τ : TracialState A) (T : A) (R : ℝ) (hR : 0 < R) :
    IsBrownMeasure τ T (angularProbability R) ↔ ∀ z : ℂ,
      fugledeKadisonDeterminant τ (T - algebraMap ℂ A z) = ENNReal.ofReal (max R ‖z‖) := by
  constructor
  · intro h z
    exact (h.2.2 z).trans (angularProbability_potential R hR z)
  · intro h
    exact ⟨inferInstance, angularProbability_compactSupport R hR.le,
      fun z => (h z).trans (angularProbability_potential R hR z).symm⟩

end BishopOperators

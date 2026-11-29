import HaagerupSchultz.Gauge
import OAI.Analysis.IrrationalRotation.Model.Spectral
import HaagerupSchultz.PotentialUniquenessLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniqueness of compactly supported measures from their logarithmic potential

Jensen's circle-average formula turns the potential on each circle into the
integral of a truncated logarithm. Taking right differences in the radius
recovers the masses of disks, including their boundaries.
-/

open MeasureTheory Set Filter Metric Real
open scoped ENNReal Topology

namespace HaagerupSchultz

private noncomputable abbrev angles := volume.restrict (Ioc 0 (2 * π))

private noncomputable def circleLog (a : ℂ) (r : ℝ) (w : ℂ) (θ : ℝ) :=
  Real.log ‖circleMap a r θ - w‖

private theorem circleLog_integral (a w : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ θ, circleLog a r w θ ∂angles = 2 * π * truncatedLog a r w := by
  have havg : circleAverage (fun z => Real.log ‖z-w‖) a r = truncatedLog a r w := by
    by_cases hw : ‖w-a‖ ≤ r
    · rw [truncatedLog, max_eq_left hw]
      exact circleAverage_log_norm_sub_const_of_mem_closedBall
        (by simpa [mem_closedBall, dist_eq_norm, abs_of_pos hr] using hw)
    · have hd : r < ‖a-w‖ := by rwa [← norm_sub_rev, ← not_le]
      have hq : 1 ≤ r⁻¹ * ‖a-w‖ := by
        rw [← div_eq_inv_mul]
        exact (one_le_div hr).2 hd.le
      rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
        posLog_eq_log (by rwa [abs_of_nonneg (zero_le_one.trans hq)]),
        Real.log_mul (inv_ne_zero hr.ne') (hr.trans hd).ne', Real.log_inv]
      rw [truncatedLog, max_eq_right (not_le.1 hw).le, norm_sub_rev]
      ring
  rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul] at havg
  change (∫ θ in Ioc 0 (2 * π), Real.log ‖circleMap a r θ - w‖) = _
  rw [← havg, ← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul]

private theorem circleLog_section_integrable (a w : ℂ) (r : ℝ) :
    Integrable (circleLog a r w) angles := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1
  exact circleIntegrable_log_norm_sub_const r

private theorem integrable_circleLog_prod {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (Function.uncurry (circleLog a r)) (μ.prod angles) := by
  have hm : Measurable (Function.uncurry (circleLog a r)) := by
    unfold Function.uncurry circleLog
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun w => circleLog_section_integrable a w r), ?_⟩
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let C := |r| + ‖a‖ + R
  apply Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    ((2 * π) * (2 * C - Real.log r))
  filter_upwards [μ.support_mem_ae] with w hw
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hi := circleLog_section_integrable a w r
  have hupper (θ : ℝ) : circleLog a r w θ ≤ C := by
    calc
      _ ≤ ‖circleMap a r θ - w‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ |r| + dist a w := norm_circleMap_sub_le _ _ _ _
      _ ≤ C := by
        rw [dist_eq_norm]
        dsimp [C]
        linarith [norm_sub_le a w, hR w hw]
  have hnorm : (∫ θ, ‖circleLog a r w θ‖ ∂angles) ≤
      ∫ θ, 2 * C - circleLog a r w θ ∂angles := by
    apply integral_mono hi.norm ((integrable_const _).sub hi)
    intro θ
    change ‖circleLog a r w θ‖ ≤ 2 * C - circleLog a r w θ
    rw [Real.norm_eq_abs]
    have hC : 0 ≤ C := by
      dsimp [C]; linarith [abs_nonneg r, norm_nonneg a, norm_nonneg w, hR w hw]
    exact abs_le.mpr ⟨by linarith, by linarith [hupper θ]⟩
  change (∫ θ, ‖circleLog a r w θ‖ ∂angles) ≤ _
  refine hnorm.trans ?_
  rw [integral_sub (integrable_const _) hi, circleLog_integral a w hr, integral_const]
  have hv : angles.real univ = 2 * π := by
    simp [angles, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  rw [hv, smul_eq_mul]
  have hl : Real.log r ≤ truncatedLog a r w := Real.log_le_log hr (le_max_left _ _)
  nlinarith [mul_le_mul_of_nonneg_left hl two_pi_pos.le]

private theorem ae_no_atom_circleMap (μ : Measure ℂ) [IsFiniteMeasure μ] (a : ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ θ ∂angles, ∀ᵐ w ∂μ, w ≠ circleMap a r θ := by
  apply (Measure.ae_ae_comm (μ := μ) (ν := angles)
    (p := fun w θ => w ≠ circleMap a r θ) ?_).1
  · filter_upwards with w
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa [Set.preimage, eq_comm] using
      ((countable_singleton w).preimage_circleMap a hr.ne').measure_zero (volume : Measure ℝ)
  · exact (measurableSet_eq_fun measurable_fst (by fun_prop)).compl

/-- Two compactly supported finite measures with the same regularized exponential
logarithmic potential agree. -/
theorem measure_eq_of_potentialAt_eq (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (heq : ∀ z, potentialAt μ z = potentialAt ν z) : μ = ν := by
  apply measure_eq_of_truncatedLog_integrals_eq μ ν hμ hν
  intro a r hr
  have hiμ := integrable_circleLog_prod hμ a hr
  have hiν := integrable_circleLog_prod hν a hr
  have hinner : ∀ᵐ θ ∂angles, (∫ w, circleLog a r w θ ∂μ) = ∫ w, circleLog a r w θ ∂ν := by
    filter_upwards [hiμ.prod_left_ae, hiν.prod_left_ae, ae_no_atom_circleMap μ a hr,
      ae_no_atom_circleMap ν a hr] with θ hm hn ham han
    have hpot := heq (circleMap a r θ)
    have hμlog := potentialAt_eq_exp_logIntegral hμ _ ham (by simpa [circleLog, norm_sub_rev] using hm)
    have hνlog := potentialAt_eq_exp_logIntegral hν _ han (by simpa [circleLog, norm_sub_rev] using hn)
    rw [hμlog, hνlog] at hpot
    apply_fun ENNReal.toReal at hpot
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hpot
    simpa only [circleLog, norm_sub_rev] using Real.exp_injective hpot
  have h := (integral_integral_swap hiμ).trans
    ((integral_congr_ae hinner).trans (integral_integral_swap hiν).symm)
  simp_rw [circleLog_integral a _ hr] at h
  rw [integral_const_mul, integral_const_mul] at h
  exact mul_left_cancel₀ two_pi_pos.ne' h

/-- A compactly supported probability is uniquely determined in the Brown
logarithmic-potential characterization. -/
theorem determinedByPotential_of_isCompact_support (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) : DeterminedByPotential μ := by
  intro ν hν hcomp heq
  let : IsProbabilityMeasure ν := hν
  exact measure_eq_of_potentialAt_eq ν μ hcomp hc heq

/-- A radial potential forces rotational invariance of a compactly supported probability. -/
theorem rotationInvariant_of_compact_radialPotential (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support)
    (hrad : ∀ c : ℂ, ‖c‖ = 1 → ∀ z : ℂ, potentialAt μ (c * z) = potentialAt μ z) :
    RotationInvariant μ :=
  rotationInvariant_of_radialPotential μ hc (determinedByPotential_of_isCompact_support μ hc) hrad

/-- At most one measure satisfies the Brown determinant characterization for a
fixed operator and tracial state. -/
theorem isBrownMeasure_unique {A : Type*} [CStarAlgebra A] (τ : OAI.Invariant233.TracialState A)
    (T : A) {μ ν : Measure ℂ} (hμ : OAI.Invariant233.IsBrownMeasure τ T μ)
    (hν : OAI.Invariant233.IsBrownMeasure τ T ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  exact measure_eq_of_potentialAt_eq μ ν hμ.2.1 hν.2.1
    (fun z => (hμ.2.2 z).symm.trans (hν.2.2 z))

end HaagerupSchultz

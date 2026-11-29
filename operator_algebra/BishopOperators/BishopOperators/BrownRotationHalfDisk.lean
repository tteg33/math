import BishopOperators.BrownRotationCircle
import BishopOperators.BrownRotation

/-!
# A single prescribed half-mass disk

On the circle of radius R, the disk with center id and radius √(d²+R²)
cuts out the closed upper semicircle. Its normalized angular measure is 1/2.
This lets the Bishop application use one specified trace identity.
-/

noncomputable section

open Real MeasureTheory HaagerupSchultz OAI.Invariant233 Set Filter
open scoped ENNReal NNReal Topology HaagerupSchultz

namespace BishopOperators

/-- The closed disk centered at id cuts the spectral circle along its diameter. -/
theorem mem_halfMassDisk_iff {R d : ℝ} (hd : 0 < d) {w : ℂ} (hw : ‖w‖ = R) :
    w ∈ Metric.closedBall ((d : ℂ) * Complex.I) (√(d ^ 2 + R ^ 2)) ↔ 0 ≤ w.im := by
  have hn : w.re * w.re + w.im * w.im = R ^ 2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw]
  rw [Metric.mem_closedBall, Complex.dist_eq, Real.le_sqrt (norm_nonneg _) (by positivity),
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, sub_zero]
  constructor
  · intro h
    by_contra! hneg
    nlinarith [mul_neg_of_pos_of_neg hd hneg]
  · intro h
    nlinarith [mul_nonneg hd.le h]

/-- The boundary meets the spectral circle in just two points. This disk is
therefore a continuity set for angular probability. -/
theorem angularProbability_halfMassDisk_boundary (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    angularProbability R (Metric.sphere ((d : ℂ) * Complex.I) (√(d ^ 2 + R ^ 2))) = 0 := by
  have hle : angularProbability R (Metric.sphere ((d : ℂ) * Complex.I) (√(d ^ 2 + R ^ 2))) ≤
      angularProbability R ({(R : ℂ)} ∪ {-(R : ℂ)}) := by
    apply measure_mono_ae
    filter_upwards [angularProbability_sphere_ae R hR.le] with w hw
    intro h
    have hn : w.re * w.re + w.im * w.im = R ^ 2 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, mem_sphere_zero_iff_norm.mp hw]
    have hs := Metric.mem_sphere.mp h
    rw [Complex.dist_eq] at hs
    have hs' : ‖w - (d : ℂ) * Complex.I‖ ^ 2 = d ^ 2 + R ^ 2 := by
      rw [hs, Real.sq_sqrt (by positivity)]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      sub_zero] at hs'
    have him : w.im = 0 := by
      apply (mul_eq_zero.mp (show d * w.im = 0 by nlinarith)).resolve_left hd.ne'
    have hre : w.re ^ 2 = R ^ 2 := by nlinarith [him]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre with hp | hm
    · exact Or.inl (Complex.ext (by simpa using hp) (by simpa using him))
    · exact Or.inr (Complex.ext (by simpa using hm) (by simpa using him))
  exact le_zero_iff.mp (hle.trans_eq (measure_union_null (angularProbability_singleton R hR.ne' _)
    (angularProbability_singleton R hR.ne' _)))

/-- The exact mass, including both endpoints of the diameter. -/
theorem angularProbability_halfMassDisk (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    angularProbability R (Metric.closedBall ((d : ℂ) * Complex.I) (√(d ^ 2 + R ^ 2))) = 1 / 2 := by
  let D := Metric.closedBall ((d : ℂ) * Complex.I) (√(d ^ 2 + R ^ 2))
  have hpar (t : ℝ) : circleMap 0 R t ∈ D ↔ 0 ≤ sin t := by
    rw [mem_halfMassDisk_iff hd (by simp [hR.le])]
    simp [circleMap_zero, Complex.mul_im, Complex.exp_ofReal_mul_I_im, hR]
  have hae : circleMap 0 R ⁻¹' D ∩ Ioc 0 (2 * π) =ᵐ[volume] Ioc 0 π := by
    filter_upwards [(countable_singleton (2 * π)).ae_notMem (volume : Measure ℝ)] with t ht
    have ht' : t ≠ 2 * π := ht
    apply propext
    simp only [mem_inter_iff, mem_preimage, hpar, mem_Ioc]
    constructor
    · rintro ⟨hs, h0, h2⟩
      refine ⟨h0, ?_⟩
      by_contra! hπ
      have hneg := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_of_le_of_ne h2 ht'))
        (show 2 * π - t < π by linarith)
      rw [sin_two_pi_sub] at hneg
      linarith
    · rintro ⟨h0, hπ⟩
      exact ⟨sin_nonneg_of_nonneg_of_le_pi h0.le hπ, h0, by linarith [pi_pos]⟩
  change angularProbability R D = _
  rw [angularProbability, Measure.smul_apply, Measure.map_apply (continuous_circleMap _ _).measurable
    Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply ((continuous_circleMap _ _).measurable Metric.isClosed_closedBall.measurableSet),
    measure_congr hae, Real.volume_Ioc, sub_zero, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos two_pi_pos]
  convert congrArg ENNReal.ofReal (show π / (2 * π) = 1 / 2 by field_simp [pi_ne_zero]) using 1
  norm_num [ENNReal.ofReal_div_of_pos]

/-- If the computed circle is the Brown measure, the dimension formula on
one fixed disk produces the required hyperinvariant half-space. -/
theorem bishop_halfSpace_of_single_disk (α : UnitAddCircle)
    (hmodel : IsTypeII1FactorWithVector (rotationAlgebra α) phaseVacuum)
    (R d : ℝ) (hR : 0 < R) (hd : 0 < d)
    (htrace : projectionTrace (rotationTrace α hmodel.2.2)
      (radialProjection (phaseLift_bishop_mem α) ((d : ℂ) * Complex.I)
        (⟨√(d ^ 2 + R ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0)) =
      angularProbability R (Metric.closedBall ((d : ℂ) * Complex.I) (√(d ^ 2 + R ^ 2)))) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  have hmass := htrace.trans (angularProbability_halfMassDisk R d hR hd)
  apply bishop_halfSpace_of_radialProjection_intermediate α hmodel ((d : ℂ) * Complex.I)
    ⟨√(d ^ 2 + R ^ 2), Real.sqrt_nonneg _⟩
  · rw [hmass]
    norm_num
  · rw [hmass]
    norm_num

end BishopOperators

import HaagerupSchultz.BrownMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Atoms and the regularized logarithmic potential

The scalar expression at zero is the one in the potential characterization of
Brown measure. An atom at zero drives the regularized logarithmic integral to
minus infinity, since the rest of a compactly supported measure contributes a
uniformly bounded amount from above.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HaagerupSchultz

/-- The exponential of the regularized logarithmic potential at zero. -/
noncomputable def potentialAtZero (μ : Measure ℂ) : ℝ≥0∞ :=
  ⨅ ε : {r : ℝ // 0 < r}, ENNReal.ofReal
    (Real.exp ((∫ z, Real.log (‖z‖ ^ 2 + ε.val) ∂μ) / 2))

/-- The corresponding logarithmic potential at an arbitrary center. -/
noncomputable def potentialAt (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ⨅ ε : {r : ℝ // 0 < r}, ENNReal.ofReal
    (Real.exp ((∫ w, Real.log (‖w - z‖ ^ 2 + ε.val) ∂μ) / 2))

@[simp] theorem potentialAt_zero (μ : Measure ℂ) : potentialAt μ 0 = potentialAtZero μ := by
  simp only [potentialAt, potentialAtZero, sub_zero]

/-- Rotating both the measure and the center preserves each regularization and hence
the full logarithmic potential. -/
theorem potentialAt_map_rotation (μ : Measure ℂ) (c z : ℂ) (hc : ‖c‖ = 1) :
    potentialAt (μ.map (fun w => c * w)) (c * z) = potentialAt μ z := by
  unfold potentialAt
  apply iInf_congr
  intro ε
  have hm : Measurable (fun w : ℂ => c * w) := measurable_const.mul measurable_id
  have hg : Measurable (fun w : ℂ => Real.log (‖w - c * z‖ ^ 2 + ε.val)) :=
    (((measurable_id.sub measurable_const).norm.pow_const 2).add_const ε.val).log
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp only [← mul_sub, norm_mul, hc, one_mul]

/-- For a compactly supported probability, a positive atom at zero forces its
regularized potential determinant there to vanish. -/
theorem potentialAtZero_eq_zero_of_atom (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) (hatom : μ ({0} : Set ℂ) ≠ 0) : potentialAtZero μ = 0 := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let C := Real.log (R ^ 2 + 1)
  have hC : 0 ≤ C := Real.log_nonneg (by nlinarith [sq_nonneg R])
  let m := μ.real ({0} : Set ℂ)
  have hm : 0 < m := ENNReal.toReal_pos hatom (measure_ne_top _ _)
  have hlow (n : ℕ) : potentialAtZero μ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    let M := (2 * n + C) / m
    have hM : 0 ≤ M := div_nonneg (by positivity) hm.le
    let ε := Real.exp (-M)
    have hε : 0 < ε := Real.exp_pos _
    have hε' : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcont : Continuous (fun z : ℂ => Real.log (‖z‖ ^ 2 + ε)) :=
      ((continuous_norm.pow 2).add continuous_const).log
        (fun z => (add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) hε).ne')
    have hint : Integrable (fun z : ℂ => Real.log (‖z‖ ^ 2 + ε)) μ := by
      have hi := hcont.continuousOn.integrableOn_compact (μ := μ) hc
      change Integrable _ (μ.restrict μ.support) at hi
      rwa [Measure.restrict_eq_self_of_ae_mem (s := μ.support) (μ := μ) μ.support_mem_ae] at hi
    have hmom : (∫ z, Real.log (‖z‖ ^ 2 + ε) ∂μ) ≤ C + m * Real.log ε := by
      calc
        _ ≤ ∫ z, C + ({0} : Set ℂ).indicator (fun _ => Real.log ε) z ∂μ := by
          apply integral_mono_ae hint ((integrable_const C).add
            ((integrable_const (Real.log ε)).indicator (measurableSet_singleton (0 : ℂ))))
          filter_upwards [μ.support_mem_ae] with z hz
          change Real.log (‖z‖ ^ 2 + ε) ≤ C + ({0} : Set ℂ).indicator (fun _ => Real.log ε) z
          by_cases h : z = 0
          · simpa [h] using le_add_of_nonneg_left hC (a := Real.log ε)
          · simp only [Set.indicator_of_notMem (show z ∉ ({0} : Set ℂ) from h), add_zero]
            apply Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
            exact add_le_add (pow_le_pow_left₀ (norm_nonneg z) (hR z hz) 2) hε'
        _ = _ := by
          rw [integral_add (integrable_const C)
            ((integrable_const (Real.log ε)).indicator (measurableSet_singleton (0 : ℂ))),
            integral_const, integral_indicator_const _ (measurableSet_singleton (0 : ℂ))]
          simp [m, smul_eq_mul]
    have hmul : m * M = 2 * n + C := by
      dsimp [M]
      field_simp
    calc
      potentialAtZero μ ≤ ENNReal.ofReal (Real.exp ((∫ z, Real.log (‖z‖ ^ 2 + ε) ∂μ) / 2)) :=
        iInf_le _ (⟨ε, hε⟩ : {r : ℝ // 0 < r})
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [show Real.log ε = -M from Real.log_exp _, mul_neg, hmul] at hmom
        linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  exact le_antisymm (ge_of_tendsto' hlim hlow) bot_le

/-- Positive determinant in the logarithmic-potential formula suffices for the
half-plane mass calculation. -/
theorem upperHalfPlane_mass_of_positivePotential (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) (hrot : RotationInvariant μ) (hpos : 0 < potentialAtZero μ) :
    μ upperHalfPlane = 1 / 2 := by
  apply upperHalfPlane_mass μ hrot
  by_contra h
  exact hpos.ne' (potentialAtZero_eq_zero_of_atom μ hc h)

end HaagerupSchultz

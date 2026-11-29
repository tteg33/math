import HaagerupSchultz.PotentialUniquenessBalls

/-!
# The unregularized potential at integrable centers

At a center with no atom where the logarithmic distance is integrable,
dominated convergence identifies the infimum of regularizations with the
exponential of the ordinary logarithmic integral.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HaagerupSchultz

theorem potentialAt_eq_exp_logIntegral {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) (z : ℂ) (ha : ∀ᵐ w ∂μ, w ≠ z)
    (hi : Integrable (fun w : ℂ => Real.log ‖w - z‖) μ) :
    potentialAt μ z = ENNReal.ofReal (Real.exp (∫ w, Real.log ‖w - z‖ ∂μ)) := by
  let F := fun (ε : ℝ) (w : ℂ) => Real.log (‖w-z‖ ^ 2 + ε)
  let g := fun w : ℂ => 2 * Real.log ‖w-z‖
  have hg : Integrable g μ := hi.const_mul 2
  have hcont (ε : ℝ) (he : 0 < ε) : Continuous (F ε) :=
    (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).log
      (fun w => (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne')
  have hF (ε : ℝ) (he : 0 < ε) : Integrable (F ε) μ :=
    integrable_of_continuous_compactSupportMeasure hc (hcont _ he)
  have hlow {ε : ℝ} (he : 0 < ε) {w : ℂ} (hw : w ≠ z) : g w ≤ F ε w := by
    have hd : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    have hl := Real.log_le_log (sq_pos_of_pos hd) (le_add_of_nonneg_right he.le)
    simpa [g, F, Real.log_pow] using hl
  have hgi : (∫ w, g w ∂μ) / 2 = ∫ w, Real.log ‖w-z‖ ∂μ := by
    simp [g, integral_const_mul]
  apply le_antisymm
  · let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
    have he1 (n : ℕ) : e n ≤ 1 := by
      change 1 / ((n : ℝ) + 1) ≤ 1
      exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hzero : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => ∫ w, F (e n) w ∂μ) atTop (𝓝 (∫ w, g w ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun w => ‖g w‖ + ‖F 1 w‖)
      · exact fun n => (hF _ (he n)).aestronglyMeasurable
      · exact hg.norm.add (hF 1 one_pos).norm
      · intro n
        filter_upwards [ha] with w hw
        have hlo := hlow (he n) hw
        have hup : F (e n) w ≤ F 1 w :=
          Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) (he n))
            (by linarith [he1 n])
        simp only [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le (g w), abs_nonneg (F 1 w)],
          by linarith [le_abs_self (F 1 w), abs_nonneg (g w)]⟩
      · filter_upwards [ha] with w hw
        have hd : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
        have ht : Tendsto (fun n => ‖w-z‖ ^ 2 + e n) atTop (𝓝 (‖w-z‖ ^ 2)) := by
          simpa using tendsto_const_nhds.add hzero
        simpa [F, g, Function.comp_def, Real.log_pow] using
          (Real.continuousAt_log (sq_pos_of_pos hd).ne').tendsto.comp ht
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hlim.div_const 2))
    rw [hgi] at ht
    exact ge_of_tendsto' ht (fun n => iInf_le _ (⟨e n, he n⟩ : {r : ℝ // 0 < r}))
  · apply le_iInf
    intro ε
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [← hgi]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply integral_mono_ae hg (hF _ ε.property)
    filter_upwards [ha] with w hw using hlow ε.property hw

end HaagerupSchultz

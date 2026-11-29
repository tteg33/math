import BishopOperators.LogWeight
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous upper approximations to the logarithm of the Bishop coefficient.
At the seam of the circle a shrinking linear ramp joins the two endpoint values. -/

noncomputable section

namespace BishopOperators

open MeasureTheory Filter Set
open scoped Topology

private def upperWeight (n : ℕ) (t : ℝ) : ℝ := max t (1 - n * t)

private theorem upperWeight_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < upperWeight n t := by
  rcases ht.eq_or_lt with h | h
  · simp [upperWeight, ← h]
  · exact h.trans_le (le_max_left _ _)

private theorem upperWeight_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) : upperWeight n t ≤ 1 :=
  max_le ht.2 (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ht.1))

/-- The bounded continuous logarithmic majorant at stage `n`. -/
def upperLogWeight (n : ℕ) : C(UnitAddCircle, ℝ) where
  toFun := AddCircle.liftIco 1 0 (fun t => Real.log (upperWeight n t))
  continuous_toFun := by
    apply AddCircle.liftIco_zero_continuous
    · simp [upperWeight]
    · apply ContinuousOn.log
      · exact (continuous_id.max (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      · exact fun t ht => (upperWeight_pos n ht.1).ne'

private theorem norm_weight_eq (x : UnitAddCircle) :
    ‖weight x‖ = (AddCircle.equivIco 1 0 x).val := by
  simp [weight, Complex.norm_real, Real.norm_of_nonneg (AddCircle.equivIco 1 0 x).property.1]

theorem log_weight_le_upper (n : ℕ) (x : UnitAddCircle) :
    Real.log ‖weight x‖ ≤ upperLogWeight n x := by
  rw [norm_weight_eq]
  let t := (AddCircle.equivIco 1 0 x).val
  change Real.log t ≤ Real.log (upperWeight n t)
  rcases (AddCircle.equivIco 1 0 x).property.1.eq_or_lt with ht | ht
  · change 0 = t at ht
    simp [← ht, upperWeight]
  · exact Real.log_le_log ht (le_max_left _ _)

theorem upperLogWeight_nonpos (n : ℕ) (x : UnitAddCircle) : upperLogWeight n x ≤ 0 :=
  Real.log_nonpos (upperWeight_pos n (AddCircle.equivIco 1 0 x).property.1).le
    (upperWeight_le_one _ ⟨(AddCircle.equivIco 1 0 x).property.1,
      by simpa using (AddCircle.equivIco 1 0 x).property.2.le⟩)

theorem tendsto_upperLogWeight (x : UnitAddCircle) :
    Tendsto (fun n => upperLogWeight n x) atTop (𝓝 (Real.log ‖weight x‖)) := by
  rw [norm_weight_eq]
  let t := (AddCircle.equivIco 1 0 x).val
  change Tendsto (fun n => Real.log (upperWeight n t)) atTop (𝓝 (Real.log t))
  apply tendsto_const_nhds.congr'
  rcases (AddCircle.equivIco 1 0 x).property.1.eq_or_lt with ht | ht
  · change 0 = t at ht
    simp [← ht, upperWeight]
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmul : 1 ≤ (n : ℝ) * t :=
      (div_le_iff₀ ht).mp (hN.le.trans (by exact_mod_cast hn))
    simp [upperWeight, max_eq_left (show 1 - n * t ≤ t by linarith)]

theorem tendsto_integral_upperLogWeight :
    Tendsto (fun n => ∫ x : UnitAddCircle, upperLogWeight n x) atTop (𝓝 (-1 : ℝ)) := by
  rw [← integral_log_weight]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖Real.log ‖weight x‖‖)
    (fun n => (upperLogWeight n).continuous.aestronglyMeasurable) integrable_log_weight.norm
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonpos (upperLogWeight_nonpos _ _), Real.norm_eq_abs]
    exact (neg_le_neg (log_weight_le_upper n x)).trans (neg_le_abs _)
  · exact Eventually.of_forall tendsto_upperLogWeight

end BishopOperators

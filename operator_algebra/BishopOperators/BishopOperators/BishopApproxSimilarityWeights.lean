import BishopOperators.IrrationalGrowth

/-! Positive continuous changes of multiplier that flatten the irrational Bishop weight.
The conjugated coefficients are uniformly bounded by one and converge pointwise
away from the single zero of the weight to its geometric mean. -/

noncomputable section

namespace BishopOperators

open Filter MeasureTheory Finset
open scoped Topology

private def rotationPrimitive (a : UnitAddCircle) (f : C(UnitAddCircle, ℝ)) (m : ℕ) :
    C(UnitAddCircle, ℝ) where
  toFun x := (m : ℝ)⁻¹ * ∑ k ∈ range m, birkhoffSum (fun y => y + a) f k x
  continuous_toFun := by
    simp only [birkhoffSum, add_right_iterate]
    fun_prop

private theorem rotationPrimitive_sub (a : UnitAddCircle) (f : C(UnitAddCircle, ℝ))
    {m : ℕ} (hm : 0 < m) (x : UnitAddCircle) :
    rotationPrimitive a f m (x+a) - rotationPrimitive a f m x =
      birkhoffAverage ℝ (fun y => y + a) f m x - f x := by
  change (m : ℝ)⁻¹ * _ - (m : ℝ)⁻¹ * _ = (m : ℝ)⁻¹ * _ - _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  let R := fun y : UnitAddCircle => y + a
  have hdiff (k : ℕ) : birkhoffSum R f k (x+a) - birkhoffSum R f k x = f (R^[k] x) - f x :=
    birkhoffSum_apply_sub_birkhoffSum R f k x
  rw [Finset.sum_congr rfl (fun k _ => hdiff k)]
  simp only [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp [birkhoffSum, R]
  rfl

/-- A sequence of real continuous transfer functions. Their coboundaries converge
to the correction from the coordinate weight to the constant geometric mean. -/
theorem exists_bishop_flattening (θ : ℝ) (hθ : Irrational θ) :
    ∃ h : ℕ → C(UnitAddCircle, ℝ),
      (∀ k x, ‖weight x‖ * Real.exp (h k (x+(θ : UnitAddCircle)) - h k x) ≤ 1) ∧
      ∀ᵐ x : UnitAddCircle, Tendsto (fun k =>
        ‖weight x‖ * Real.exp (h k (x+(θ : UnitAddCircle)) - h k x)) atTop
        (𝓝 (Real.exp (-1))) := by
  let a : UnitAddCircle := θ
  let average k := birkhoffAverage ℝ (fun y => y+a) (upperLogWeight k)
  let mean k := ∫ x : UnitAddCircle, upperLogWeight k x
  have hnear (k : ℕ) : ∃ m : ℕ, 0 < m ∧ ∀ x, dist (average k m x) (mean k) < (k+1 : ℝ)⁻¹ := by
    have hu := OAI.InvariantProjection.UniformRotationAverage.tendstoUniformly_real hθ (upperLogWeight k)
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)
    have hp : 0 < (k+1 : ℝ)⁻¹ := by positivity
    apply Filter.Eventually.exists (f := (atTop : Filter ℕ))
    filter_upwards [Metric.tendstoUniformly_iff.mp hu _ hp, eventually_gt_atTop (0 : ℕ)]
      with n hn hnpos
    refine ⟨hnpos, fun x => ?_⟩
    simpa only [average, mean, a, hvol, dist_comm] using hn x
  choose m hm haccuracy using hnear
  let h (k : ℕ) := rotationPrimitive a (upperLogWeight k) (m k)
  have hc (k : ℕ) (x : UnitAddCircle) :
      h k (x+a) - h k x = average k (m k) x - upperLogWeight k x :=
    rotationPrimitive_sub _ _ (hm k) _
  refine ⟨h, ?_, ?_⟩
  · intro k x
    rw [hc]
    have hnonpos : average k (m k) x ≤ 0 := by
      change ((m k : ℝ)⁻¹) * (∑ j ∈ range (m k), _) ≤ 0
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      exact Finset.sum_nonpos (fun _ _ => upperLogWeight_nonpos _ _)
    by_cases hz : weight x = 0
    · simp [hz]
    rw [← Real.exp_log (norm_pos_iff.mpr hz), ← Real.exp_add, Real.exp_le_one_iff]
    linarith [log_weight_le_upper k x]
  · filter_upwards [ae_weight_ne_zero] with x hx
    have havg : Tendsto (fun k => average k (m k) x) atTop (𝓝 (-1 : ℝ)) := by
      apply tendsto_integral_upperLogWeight.congr_dist
      apply squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mean, one_div, dist_comm] using (haccuracy k x).le
    have hlim := (Real.continuous_exp.continuousAt.tendsto.comp (havg.sub (tendsto_upperLogWeight x))).const_mul ‖weight x‖
    have he : ‖weight x‖ * Real.exp (-1 - Real.log ‖weight x‖) = Real.exp (-1) := by
      rw [Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hx)]
      field_simp [(norm_pos_iff.mpr hx).ne']
    change Tendsto (fun k => ‖weight x‖ * Real.exp (h k (x+a) - h k x)) atTop _
    simpa only [hc, he, Function.comp_apply] using hlim
end BishopOperators

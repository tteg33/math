import HaagerupSchultz.StopLossRigidity

/-! The right difference quotient of the expected excess tends to the
probability of the strict upper half-line. Equality of these transforms
therefore determines the entire probability law, including its atoms. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HaagerupSchultz

private def width (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

private lemma width_pos (n : ℕ) : 0 < width n := by dsimp [width]; positivity

private def tailRamp (a u : ℝ) (n : ℕ) : ℝ :=
  (max (u-a) 0 - max (u-(a+width n)) 0) / width n

private lemma tailRamp_mem (a u : ℝ) (n : ℕ) : tailRamp a u n ∈ Icc (0:ℝ) 1 := by
  have hw := width_pos n
  unfold tailRamp
  constructor
  · apply div_nonneg _ hw.le
    exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · rw [div_le_iff₀ hw, one_mul]
    rcases le_total u a with h|h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]
      rcases le_total u (a+width n) with h'|h'
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith

private lemma tailRamp_tendsto (a u : ℝ) :
    Tendsto (tailRamp a u) atTop (𝓝 (if a < u then 1 else 0)) := by
  have hwidth : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases h : a < u
  · simp only [ite_true, h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hwidth.eventually_lt_const (sub_pos.mpr h)] with n hn
    change 1 = (max (u-a) 0 - max (u-(a+width n)) 0) / width n
    rw [max_eq_left (by linarith), max_eq_left (by linarith), eq_div_iff (width_pos n).ne']
    ring
  · simp only [ite_false, h]
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp [tailRamp]
    rw [max_eq_right (by linarith), max_eq_right (by linarith [width_pos n]), sub_self, zero_div]

private theorem stopLoss_tailLimit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) (a : ℝ) :
    Tendsto (fun n => (stopLoss μ f a - stopLoss μ f (a+width n)) / width n) atTop
      (𝓝 (μ.real {x | a < f x})) := by
  have hhinge (b : ℝ) : Integrable (fun x => max (f x - b) 0) μ :=
    (hi.sub (integrable_const b)).sup (integrable_zero _ _ _)
  have hI (n : ℕ) :
      (∫ x, tailRamp a (f x) n ∂μ) = (stopLoss μ f a - stopLoss μ f (a+width n)) / width n := by
    simp only [tailRamp, integral_div, integral_sub (hhinge _) (hhinge _), stopLoss]
  have hmeas : MeasurableSet {x | a < f x} := measurableSet_lt measurable_const hf
  have hind : (∫ x, (if a < f x then (1:ℝ) else 0) ∂μ) = μ.real {x | a < f x} := by
    exact integral_indicator_one hmeas
  rw [← hind]
  simp_rw [← hI]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    exact (by dsimp [tailRamp]; fun_prop : Measurable (fun x => tailRamp a (f x) n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (tailRamp_mem a (f x) n).1] using (tailRamp_mem a (f x) n).2
  · exact Eventually.of_forall fun x => tailRamp_tendsto a (f x)

/-- Local transform equality just to the right of a cutoff determines its
closed-half-line mass. Atoms at the cutoff are included. -/
theorem measure_le_eq_of_stopLoss_eqOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g ν) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, stopLoss μ f t = stopLoss ν g t) :
    μ {x | f x ≤ a} = ν {y | g y ≤ a} := by
  have hwidth : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htail := stopLoss_tailLimit hf hfi a
  have he : (fun n => (stopLoss μ f a - stopLoss μ f (a+width n)) / width n) =ᶠ[atTop]
      (fun n => (stopLoss ν g a - stopLoss ν g (a+width n)) / width n) := by
    filter_upwards [hwidth.eventually_lt_const (sub_pos.mpr hab)] with n hn
    rw [h a ⟨le_rfl, hab.le⟩, h _ ⟨by linarith [width_pos n], by linarith⟩]
  have hout := tendsto_nhds_unique (htail.congr' he) (stopLoss_tailLimit hg hgi a)
  have hout' := congrArg ENNReal.ofReal hout
  rw [ofReal_measureReal, ofReal_measureReal] at hout'
  have hfc : {x | f x ≤ a} = {x | a < f x}ᶜ := by ext; simp
  have hgc : {y | g y ≤ a} = {y | a < g y}ᶜ := by ext; simp
  rw [hfc, hgc, measure_compl (measurableSet_lt measurable_const hf) (measure_ne_top _ _),
    measure_compl (measurableSet_lt measurable_const hg) (measure_ne_top _ _), hout',
    measure_univ, measure_univ]

/-- Equal stop-loss transforms determine the laws of integrable real random variables. -/
theorem map_eq_of_stopLoss_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g ν)
    (h : ∀ t, stopLoss μ f t = stopLoss ν g t) : μ.map f = ν.map g := by
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hf measurableSet_Iic, Measure.map_apply hg measurableSet_Iic]
  exact measure_le_eq_of_stopLoss_eqOn hf hg hfi hgi (lt_add_one a) (fun t _ => h t)

end HaagerupSchultz

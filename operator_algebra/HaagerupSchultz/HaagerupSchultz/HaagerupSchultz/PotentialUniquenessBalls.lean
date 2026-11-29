import HaagerupSchultz.LogPotential
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recovering disk masses from truncated logarithmic integrals

A right difference quotient in the logarithm of the truncation radius converges
to the indicator of the closed disk. Besicovitch's covering theorem then recovers
a finite Borel measure from these disk masses.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace HaagerupSchultz

theorem integrable_of_continuous_compactSupportMeasure {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) {f : ℂ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) hc
  change Integrable _ (μ.restrict μ.support) at hi
  rwa [Measure.restrict_eq_self_of_ae_mem (s := μ.support) (μ := μ) μ.support_mem_ae] at hi

/-- Logarithmic distance with a lower cutoff at radius `r`. -/
noncomputable def truncatedLog (a : ℂ) (r : ℝ) (w : ℂ) : ℝ :=
  Real.log (max r ‖w - a‖)

theorem continuous_truncatedLog (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (truncatedLog a r) :=
  (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun _ => (lt_of_lt_of_le hr (le_max_left _ _)).ne')

private theorem trunc_diff {r h d : ℝ} (hr : 0 < r) (hh : 0 < h) :
    0 ≤ Real.log (max (r * Real.exp h) d) - Real.log (max r d) ∧
      Real.log (max (r * Real.exp h) d) - Real.log (max r d) ≤ h := by
  have he : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  have hmr := lt_of_lt_of_le hr (le_max_left r d)
  have hre : r ≤ r * Real.exp h := le_mul_of_one_le_right hr.le he
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hmr (max_le_max_right d hre))
  · have hbound : max (r * Real.exp h) d ≤ (max r d) * Real.exp h := by
      apply max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      exact (le_max_right _ _).trans (le_mul_of_one_le_right hmr.le he)
    have hl := Real.log_le_log (lt_of_lt_of_le (mul_pos hr (Real.exp_pos _)) (le_max_left _ _))
      hbound
    rw [Real.log_mul hmr.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    linarith

private theorem tendsto_diskDifference (μ : Measure ℂ) [IsFiniteMeasure μ]
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ =>
      ∫ w, (truncatedLog a (r * Real.exp (1 / ((n : ℝ) + 1))) w - truncatedLog a r w)
        / (1 / ((n : ℝ) + 1)) ∂μ) atTop (𝓝 (μ.real (closedBall a r))) := by
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrad : Tendsto (fun n => r * Real.exp (h n)) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hlim)
  have hi : (∫ w, (closedBall a r).indicator (fun _ => (1 : ℝ)) w ∂μ) =
      μ.real (closedBall a r) := by
    rw [integral_indicator_const _ isClosed_closedBall.measurableSet]
    simp
  rw [← hi]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact (((continuous_truncatedLog a (mul_pos hr (Real.exp_pos _))).sub
      (continuous_truncatedLog a hr)).div_const _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with w
    obtain ⟨hn,hu⟩ := trunc_diff (d := ‖w-a‖) hr (hp n)
    change ‖(Real.log (max (r * Real.exp (h n)) ‖w-a‖) -
      Real.log (max r ‖w-a‖)) / h n‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (hp n).le)]
    exact (div_le_one (hp n)).2 hu
  · filter_upwards with w
    by_cases hw : w ∈ closedBall a r
    · have hd : ‖w - a‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
      rw [indicator_of_mem hw]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      have hre : r ≤ r * Real.exp (h n) :=
        le_mul_of_one_le_right hr.le (Real.one_le_exp (hp n).le)
      change 1 = (Real.log (max (r * Real.exp (h n)) ‖w - a‖) -
        Real.log (max r ‖w - a‖)) / h n
      rw [max_eq_left (hd.trans hre), max_eq_left hd, Real.log_mul hr.ne' (Real.exp_pos _).ne',
        Real.log_exp, add_sub_cancel_left, div_self (hp n).ne']
    · have hd : r < ‖w - a‖ := by simpa [mem_closedBall, dist_eq_norm] using hw
      rw [indicator_of_notMem hw]
      apply tendsto_const_nhds.congr'
      filter_upwards [hrad.eventually_lt_const hd] with n hn
      change 0 = (Real.log (max (r * Real.exp (h n)) ‖w - a‖) -
        Real.log (max r ‖w - a‖)) / h n
      rw [max_eq_right hn.le, max_eq_right hd.le, sub_self, zero_div]

/-- Finite Borel measures on the plane agree if their masses agree on all
positive-radius closed disks. -/
theorem measure_eq_of_closedBall_eq (μ ν : Measure ℂ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ a r, 0 < r → μ (closedBall a r) = ν (closedBall a r)) : μ = ν := by
  suffices hle : ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ a r, 0 < r → μ (closedBall a r) = ν (closedBall a r)) → μ ≤ ν by
    exact le_antisymm (hle μ ν h) (hle ν μ fun a r hr => (h a r hr).symm)
  intro μ ν _ _ heq s
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨t, r, hct, _, hr, hcover, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le ν
      (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne') (fun _ => Ioi 0) s
      (fun _ _ δ hδ => ⟨δ / 2, half_pos hδ, half_pos hδ, half_lt_self hδ⟩)
  calc
    μ s ≤ μ (⋃ x ∈ t, closedBall x (r x)) := measure_mono hcover
    _ ≤ ∑' x : t, μ (closedBall x (r x)) := measure_biUnion_le μ hct _
    _ = ∑' x : t, ν (closedBall x (r x)) := tsum_congr fun x => heq _ _ (hr x x.property)
    _ ≤ _ := hsum

/-- Equality of the integrals of all truncated logarithmic distance functions
determines a compactly supported finite measure on the plane. -/
theorem measure_eq_of_truncatedLog_integrals_eq (μ ν : Measure ℂ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : ∀ a r, 0 < r → (∫ w, truncatedLog a r w ∂μ) = ∫ w, truncatedLog a r w ∂ν) :
    μ = ν := by
  apply measure_eq_of_closedBall_eq
  intro a r hr
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hlim := tendsto_diskDifference μ a hr
  apply tendsto_nhds_unique hlim
  apply (tendsto_diskDifference ν a hr).congr'
  filter_upwards with n
  have he : 0 < r * Real.exp (1 / ((n : ℝ) + 1)) := mul_pos hr (Real.exp_pos _)
  rw [integral_div, integral_div,
    integral_sub (integrable_of_continuous_compactSupportMeasure hν (continuous_truncatedLog a he))
      (integrable_of_continuous_compactSupportMeasure hν (continuous_truncatedLog a hr)),
    integral_sub (integrable_of_continuous_compactSupportMeasure hμ (continuous_truncatedLog a he))
      (integrable_of_continuous_compactSupportMeasure hμ (continuous_truncatedLog a hr)), h a _ he,
    h a _ hr]

end HaagerupSchultz

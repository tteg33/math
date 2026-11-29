import HaagerupSchultz.VacuumSpectralMeasure
import HaagerupSchultz.RadialCutoffBounds
import HaagerupSchultz.SpectralTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! At a continuity point, lower and upper continuous ramps determine
the mass of a closed spectral half-line. -/

noncomputable section

open Filter Set MeasureTheory OAI.Invariant233
open scoped ENNReal Topology

namespace HaagerupSchultz

theorem integral_logCutoffRamp_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ}
    (hno : μ {a} = 0) {b c : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 a))
    (hc : Tendsto c atTop (𝓝 a)) (hbc : ∀ n, b n < c n) :
    Tendsto (fun n : ℕ => ∫ x, logCutoffRamp (b n) (c n) x ∂μ) atTop (𝓝 ((μ (Iic a)).toReal)) := by
  let f := (Iic a).indicator (fun _ : ℝ => (1 : ℝ))
  have hlim : Tendsto (fun n : ℕ => ∫ x, logCutoffRamp (b n) (c n) x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (continuous_ramp _ _).aestronglyMeasurable) (integrable_const 1)
    · intro n
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (ramp_mem _ _ _).1]
        exact (ramp_mem _ _ _).2
    · have hne : ∀ᵐ x ∂μ, x ≠ a := by simpa [ae_iff] using hno
      filter_upwards [hne] with x hx
      rcases lt_or_gt_of_ne hx with hx | hx
      · have hf : f x = 1 := by simp [f, hx.le]
        rw [hf]
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_order.mp hb).1 x hx] with n hxn
        exact (ramp_one (hbc n) hxn).symm
      · have hf : f x = 0 := by simp [f, not_le.mpr hx]
        rw [hf]
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_order.mp hc).2 x hx] with n hxn
        exact (ramp_zero (hbc n) hxn).symm
  simpa [f, integral_indicator measurableSet_Iic, measureReal_def] using hlim

/-- A quantity squeezed between all continuous ramps below and above a
threshold is exactly the mass there when the measure assigns its endpoint zero. -/
theorem eq_measure_Iic_of_ramp_sandwich (μ : Measure ℝ) [IsFiniteMeasure μ] {a p : ℝ}
    (hno : μ {a} = 0)
    (hsand : ∀ b c d e : ℝ, b < c → c < a → a < d → d < e →
      (∫ x, logCutoffRamp b c x ∂μ) ≤ p ∧ p ≤ ∫ x, logCutoffRamp d e x ∂μ) :
    p = (μ (Iic a)).toReal := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h2ε : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by simpa using hε₀.const_mul 2
  have h (n : ℕ) := hsand (a - 2*ε n) (a - ε n) (a + ε n) (a + 2*ε n)
    (by linarith [hε n]) (by linarith [hε n]) (by linarith [hε n]) (by linarith [hε n])
  apply le_antisymm
  · apply ge_of_tendsto' (integral_logCutoffRamp_tendsto μ hno
      (b := fun n => a + ε n) (c := fun n => a + 2*ε n)
      (by simpa using tendsto_const_nhds.add hε₀) (by simpa using tendsto_const_nhds.add h2ε)
      (fun n => by linarith [hε n]))
    exact fun n => (h n).2
  · apply le_of_tendsto' (integral_logCutoffRamp_tendsto μ hno
      (b := fun n => a - 2*ε n) (c := fun n => a - ε n)
      (by simpa using tendsto_const_nhds.sub h2ε) (by simpa using tendsto_const_nhds.sub hε₀)
      (fun n => by linarith [hε n]))
    exact fun n => (h n).1

/-- At a nonatomic threshold, upper and lower cutoff integrals can be chosen
arbitrarily close, with a strict gap between their transition intervals. -/
theorem exists_ramp_gap_lt (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ)
    (hno : μ {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b c d e : ℝ, b < c ∧ c ≤ a ∧ a < d ∧ d < e ∧
      (∫ x, logCutoffRamp d e x ∂μ) - (∫ x, logCutoffRamp b c x ∂μ) < ε := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul 2
  have hi := integral_logCutoffRamp_tendsto μ hno
    (b := fun n => a + δ n) (c := fun n => a + 2*δ n)
    (by simpa using tendsto_const_nhds.add hδ) (by simpa using tendsto_const_nhds.add h2)
    (fun n => by linarith [hp n])
  have lo := integral_logCutoffRamp_tendsto μ hno
    (b := fun n => a - 2*δ n) (c := fun n => a - δ n)
    (by simpa using tendsto_const_nhds.sub h2) (by simpa using tendsto_const_nhds.sub hδ)
    (fun n => by linarith [hp n])
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (hi.sub lo)).2 ε (by simpa using hε)).exists
  exact ⟨a-2*δ n, a-δ n, a+δ n, a+2*δ n, by linarith [hp n], by linarith [hp n],
    by linarith [hp n], by linarith [hp n], hn⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- At a continuity point of the scalar spectral distribution, the radial
projection has the same vacuum expectation as the closed spectral half-line. -/
theorem vectorTrace_radialAtLog_eq_vacuumSpectralMeasure (Ω : H) {S L : H →L[ℂ] H}
    (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (a : ℝ)
    (hno : vacuumSpectralMeasure Ω L hL {a} = 0) :
    (vectorTrace Ω (radialAtLog S a).starProjection).re =
      ((vacuumSpectralMeasure Ω L hL) (Iic a)).toReal := by
  apply eq_measure_Iic_of_ramp_sandwich _ hno
  intro b c d e hbc hca had hde
  rw [integral_vacuumSpectralMeasure Ω L hL _ (continuous_ramp b c),
    integral_vacuumSpectralMeasure Ω L hL _ (continuous_ramp d e)]
  exact radialAtLog_ramp_sandwich hS hL hconv hC hbc hca.le had hde Ω

open scoped HaagerupSchultz in
/-- The trace of the actual radial projection for a translated operator, at
a positive radius parameterized by its logarithm. -/
theorem radialProjection_trace_eq_vacuumSpectralMeasure {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hτ : ∀ A : M, τ A = vectorTrace Ω A)
    {T : H →L[ℂ] H} (hT : T ∈ M) (z : ℂ) (a : ℝ) (L : H →L[ℂ] H)
    (hS : IsUnit (T - algebraMap ℂ (H →L[ℂ] H) z)) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower (T - algebraMap ℂ (H →L[ℂ] H) z) n x)
      atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower (T - algebraMap ℂ (H →L[ℂ] H) z) n‖ ≤ C)
    (hno : vacuumSpectralMeasure Ω L hL {a} = 0) :
    projectionTrace τ (radialProjection hT z ⟨Real.exp a, (Real.exp_pos _).le⟩) =
      vacuumSpectralMeasure Ω L hL (Iic a) := by
  unfold projectionTrace
  rw [hτ]
  change ENNReal.ofReal (vectorTrace Ω (radialAtLog _ a).starProjection).re = _
  rw [vectorTrace_radialAtLog_eq_vacuumSpectralMeasure Ω hS hL hconv hC a hno,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end HaagerupSchultz

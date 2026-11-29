import BishopOperators.BrownRotationCircle
import BishopOperators.BrownRotationExterior

/-!
# Reconstructing the circular Brown law from the center and exterior

A radial nondecreasing shifted determinant whose value at zero equals an
upper bound for the spectral radius is completely determined. This reduces
existence of the Bishop Brown measure to explicit operator inequalities.
-/

noncomputable section

open MeasureTheory OAI.Invariant233 Filter Set
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A]

/-- Translating the operator translates its Brown measure by the same scalar. -/
theorem isBrownMeasure_sub_scalar (τ : TracialState A) (T : A) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ T μ) (b : ℂ) :
    IsBrownMeasure τ (T - algebraMap ℂ A b) (μ.map (fun w => w - b)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let f : ℂ → ℂ := fun w => w - b
  have hf : Continuous f := continuous_id.sub continuous_const
  have hcompact := hμ.2.1.image hf
  refine ⟨⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ]; simp⟩, ?_, ?_⟩
  · apply hcompact.of_isClosed_subset Measure.isClosed_support
    apply Measure.support_subset_of_isClosed hcompact.isClosed
    apply (mem_ae_map_iff hf.measurable.aemeasurable hcompact.measurableSet).2
    filter_upwards [μ.support_mem_ae] with w hw using mem_image_of_mem f hw
  · intro z
    rw [sub_sub, ← map_add, hμ.2.2]
    unfold logarithmicPotentialDeterminant
    apply iInf_congr
    intro ε
    have hg : Measurable (fun w : ℂ => Real.log (‖w - z‖ ^ 2 + ε.val)) :=
      (((measurable_id.sub measurable_const).norm.pow_const 2).add_const ε.val).log
    rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
    simp only [f, sub_sub]

/-- The shifted determinant is radial under a trace-preserving circle action. -/
theorem determinant_sub_scalar_eq_norm_of_gauge (τ : TracialState A) (T : A)
    (hg : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A, (∀ B, τ (e B) = τ B) ∧ e T = c • T)
    (z : ℂ) :
    fugledeKadisonDeterminant τ (T - algebraMap ℂ A z) =
      fugledeKadisonDeterminant τ (T - algebraMap ℂ A (‖z‖ : ℂ)) := by
  by_cases hz : z = 0
  · simp [hz]
  let c : ℂ := z / ‖z‖
  have hnorm := norm_ne_zero_iff.mpr hz
  have hc : ‖c‖ = 1 := by simp [c, hnorm, Complex.norm_real]
  have hz' : c * (‖z‖ : ℂ) = z := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)
  obtain ⟨e, he, hT⟩ := hg c hc
  have heq : e (T - algebraMap ℂ A z) = c • (T - algebraMap ℂ A (‖z‖ : ℂ)) := by
    have hex : e (algebraMap ℂ A z) = algebraMap ℂ A z := e.commutes z
    rw [map_sub, hex, hT]
    simp only [Algebra.smul_def, mul_sub, ← map_mul, hz']
  rw [← determinant_gauge_map τ e he, heq, determinant_unitPhase τ c hc]

/-- A monotone radial determinant with matching central value and spectral
radius bound is the potential of normalized angular measure. -/
theorem angularProbability_isBrownMeasure_of_monotone [Nontrivial A]
    (τ : TracialState A) (T : A)
    (hg : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A, (∀ B, τ (e B) = τ B) ∧ e T = c • T)
    {R : ℝ} (hR : 0 < R)
    (hcenter : fugledeKadisonDeterminant τ T = ENNReal.ofReal R)
    (hradius : spectralRadius ℂ T ≤ ENNReal.ofReal R)
    (hmono : MonotoneOn (fun t : ℝ => fugledeKadisonDeterminant τ (T - algebraMap ℂ A (t : ℂ)))
      (Ici 0)) : IsBrownMeasure τ T (angularProbability R) := by
  apply (angularProbability_isBrownMeasure_iff τ T R hR).2
  intro z
  have hext {w : ℂ} (hw : R < ‖w‖) := determinant_sub_scalar_of_moments_zero τ T
    (trace_pow_zero_of_gauge τ T hg) (hradius.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hR.trans hw)).mpr hw))
  by_cases hz : R < ‖z‖
  · simpa only [max_eq_right hz.le] using hext hz
  rw [max_eq_left (le_of_not_gt hz), determinant_sub_scalar_eq_norm_of_gauge τ T hg z]
  apply le_antisymm
  · let r (n : ℕ) := R + 1 / ((n : ℝ) + 1)
    have hr (n : ℕ) : R < r n := by dsimp [r]; exact lt_add_of_pos_right R (by positivity)
    have hlim : Tendsto (fun n : ℕ => r n) atTop (𝓝 R) := by
      simpa [r] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply ge_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
    intro n
    have hx : ‖((r n : ℝ) : ℂ)‖ = r n := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hR.trans (hr n)).le]
    calc
      _ ≤ fugledeKadisonDeterminant τ (T - algebraMap ℂ A (r n : ℂ)) :=
        hmono (norm_nonneg _) (hR.trans (hr n)).le ((le_of_not_gt hz).trans (hr n).le)
      _ = ENNReal.ofReal ‖((r n : ℝ) : ℂ)‖ := hext (hx.symm ▸ hr n)
      _ = _ := congrArg ENNReal.ofReal hx
  · have h := hmono (show (0 : ℝ) ∈ Ici 0 from by simp) (norm_nonneg z) (norm_nonneg z)
    simpa only [Complex.ofReal_zero, map_zero, sub_zero, hcenter] using h

end BishopOperators

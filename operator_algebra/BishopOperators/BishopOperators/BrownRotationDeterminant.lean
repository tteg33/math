import BishopOperators.ClassicalApplication
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The exact determinant of the unshifted Bishop lift

A dominated limit removes the positive regularization in the logarithmic
integral. For the classical weight the resulting determinant is exactly exp(-1).
-/

open Filter MeasureTheory OAI.Invariant233
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

/-- For a bounded, almost everywhere positive function with integrable logarithm,
the positive regularizations recover its ordinary logarithmic integral. -/
theorem regularized_geometric_mean_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hpos : ∀ᵐ x ∂μ, 0 < f x) {R : ℝ} (hbound : ∀ᵐ x ∂μ, f x ≤ R)
    (hlog : Integrable (fun x => Real.log (f x)) μ) :
    (⨅ ε : {r : ℝ // 0 < r}, ENNReal.ofReal
      (Real.exp ((∫ x, Real.log ((f x) ^ 2 + ε.val) ∂μ) / 2))) =
      ENNReal.ofReal (Real.exp (∫ x, Real.log (f x) ∂μ)) := by
  let F (t : ℝ) (x : X) := Real.log ((f x) ^ 2 + t)
  let b (t : ℝ) (x : X) := 2 * |Real.log (f x)| + |Real.log (R ^ 2 + t)|
  have hb (t : ℝ) : Integrable (b t) μ :=
    (hlog.abs.const_mul 2).add (integrable_const _)
  have hmeas (t : ℝ) : Measurable (F t) := ((hf.pow_const 2).add_const t).log
  have hlower {x} (hx : 0 < f x) {t : ℝ} (ht : 0 ≤ t) :
      2 * Real.log (f x) ≤ F t x := by
    simpa [F, Real.log_pow] using
      Real.log_le_log (sq_pos_of_pos hx) (le_add_of_nonneg_right ht)
  have hdom {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
      ∀ᵐ x ∂μ, ‖F t x‖ ≤ b s x := by
    filter_upwards [hpos, hbound] with x hx hRx
    have hi : F t x ≤ Real.log (R ^ 2 + s) :=
      Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) ht)
        (add_le_add (pow_le_pow_left₀ hx.le hRx 2) hts)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [b]
    constructor
    · linarith [hlower hx ht.le, neg_abs_le (Real.log (f x)), abs_nonneg (Real.log (R ^ 2 + s))]
    · linarith [le_abs_self (Real.log (R ^ 2 + s)), abs_nonneg (Real.log (f x))]
  have haux : (∫ x, 2 * Real.log (f x) ∂μ) / 2 = ∫ x, Real.log (f x) ∂μ := by
    rw [integral_const_mul]
    ring
  apply le_antisymm
  · let e (n : ℕ) := 1 / ((n : ℝ) + 1)
    have he (n : ℕ) : 0 < e n := by unfold e; positivity
    have hconv : Tendsto (fun n : ℕ => ∫ x, F (e n) x ∂μ) atTop
        (𝓝 (∫ x, 2 * Real.log (f x) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (b 1)
        (fun n => (hmeas _).aestronglyMeasurable) (hb _)
      · intro n
        apply hdom (he n)
        exact (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      · filter_upwards [hpos] with x hx
        have hl : Tendsto (fun n => (f x) ^ 2 + e n) atTop (𝓝 ((f x) ^ 2)) := by
          simpa [e] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [F, Function.comp_def, Real.log_pow] using
          (Real.continuousAt_log (sq_pos_of_pos hx).ne').tendsto.comp hl
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hconv.div_const (2 : ℝ)))
    rw [haux] at hlim
    apply ge_of_tendsto' hlim
    intro n
    exact iInf_le (fun ε : {r : ℝ // 0 < r} => ENNReal.ofReal
      (Real.exp ((∫ x, F ε.val x ∂μ) / 2))) ⟨e n, he n⟩
  · apply le_iInf
    intro ε
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [← haux]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact integral_mono_ae (hlog.const_mul _) ((hb ε.val).mono' (hmeas _).aestronglyMeasurable
      (hdom ε.property le_rfl)) (hpos.mono fun x hx => hlower hx ε.property.le)

/-- Exact Fuglede–Kadison determinant at the center of the gauge action. -/
theorem bishop_determinant_of_vacuum (α : UnitAddCircle)
    (τ : TracialState (rotationAlgebra α))
    (hvac : ∀ g : C(unitInterval, ℂ), τ (intervalRepresentation α g) =
      vectorTrace phaseVacuum (intervalRepresentation α g)) :
    fugledeKadisonDeterminant τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) =
      ENNReal.ofReal (Real.exp (-1)) := by
  unfold fugledeKadisonDeterminant
  simp only [bishop_regularizedTrace_of_vacuum α τ hvac]
  rw [regularized_geometric_mean_eq volume _ weight_measurable.norm
    (ae_weight_ne_zero.mono fun _ h => norm_pos_iff.mpr h) (R := 1)
    (Filter.Eventually.of_forall norm_weight_le_one) integrable_log_weight, integral_log_weight]

end BishopOperators

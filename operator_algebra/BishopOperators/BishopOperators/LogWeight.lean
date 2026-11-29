import BishopOperators.Classical
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The logarithmic integral of the classical Bishop weight

Lebesgue measure on the half-open fundamental interval gives Haar probability
on the unit additive circle. The representative defining `weight` is exactly
the coordinate on this interval. Its real logarithm integrates to minus one.
-/

open MeasureTheory Set
open scoped ENNReal

namespace BishopOperators

/-- Evaluation of the logarithmic integral for the classical coefficient on its
fundamental interval. -/
theorem integral_log_coordinate : (∫ t in Ico (0 : ℝ) 1, Real.log t) = -1 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log_from_zero]
  simp

/-- For the actual complex-valued coefficient occurring in the Bishop operator,
the logarithmic integral against Haar probability is minus one. -/
theorem integral_log_weight : (∫ θ : UnitAddCircle, Real.log ‖weight θ‖) = -1 := by
  calc
    (∫ θ : UnitAddCircle, Real.log ‖weight θ‖) =
        ∫ t in Ioc 0 (0 + 1 : ℝ), Real.log ‖weight (t : UnitAddCircle)‖ :=
      (UnitAddCircle.integral_preimage 0 (fun θ => Real.log ‖weight θ‖)).symm
    _ = ∫ t in Ico 0 (0 + 1 : ℝ), Real.log ‖weight (t : UnitAddCircle)‖ :=
      integral_Ico_eq_integral_Ioc.symm
    _ = ∫ t in Ico 0 (0 + 1 : ℝ), Real.log t := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      simp [weight, AddCircle.equivIco_coe_eq ht, Complex.norm_real, Real.norm_of_nonneg ht.1]
    _ = -1 := by simpa using integral_log_coordinate

theorem integrable_log_weight : Integrable (fun θ : UnitAddCircle => Real.log ‖weight θ‖) := by
  by_contra h
  have hzero := integral_undef h
  rw [integral_log_weight] at hzero
  norm_num at hzero

/-- The geometric mean that enters the determinant calculation. -/
theorem geometricMean_weight :
    Real.exp (∫ θ : UnitAddCircle, Real.log ‖weight θ‖) = Real.exp (-1) :=
  congrArg Real.exp integral_log_weight


/-- The coordinate vanishes only at the identity, which has zero Haar mass. -/
theorem ae_weight_ne_zero : ∀ᵐ θ : UnitAddCircle, weight θ ≠ 0 := by
  have hae : ∀ᵐ θ : UnitAddCircle, θ ≠ 0 := by
    have hz : (volume : Measure UnitAddCircle) {0} = 0 := by
      simpa using AddCircle.volume_closedBall 1 (x := (0 : UnitAddCircle)) 0
    simpa [ae_iff] using hz
  filter_upwards [hae] with θ hθ
  intro hw
  apply hθ
  change (((AddCircle.equivIco 1 0 θ).val : ℝ) : ℂ) = 0 at hw
  have hx : (AddCircle.equivIco 1 0 θ).val = 0 := by exact_mod_cast hw
  calc
    θ = (((AddCircle.equivIco 1 0 θ).val : ℝ) : UnitAddCircle) := AddCircle.coe_equivIco.symm
    _ = 0 := by simp [hx]

/-- The lower bound needed in the determinant argument, in the regularized scalar
integral formulation. It holds uniformly for every positive regularization. -/
theorem exp_neg_one_le_regularized_weight :
    ENNReal.ofReal (Real.exp (-1)) ≤
      ⨅ ε : {r : ℝ // 0 < r}, ENNReal.ofReal
        (Real.exp ((∫ θ : UnitAddCircle, Real.log (‖weight θ‖ ^ 2 + ε.val)) / 2)) := by
  apply le_iInf
  intro ε
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hmeas := ((weight_measurable.norm.pow_const 2).add_const ε.val).log
  have hreg : Integrable (fun θ : UnitAddCircle => Real.log (‖weight θ‖ ^ 2 + ε.val)) := by
    refine (integrable_const (|Real.log ε.val| + |Real.log (1 + ε.val)|)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [] with θ
    have hlo : Real.log ε.val ≤ Real.log (‖weight θ‖ ^ 2 + ε.val) :=
      Real.log_le_log ε.property (le_add_of_nonneg_left (sq_nonneg _))
    have hhi : Real.log (‖weight θ‖ ^ 2 + ε.val) ≤ Real.log (1 + ε.val) := by
      apply Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) ε.property)
      nlinarith [norm_weight_le_one θ, norm_nonneg (weight θ)]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ε.val), abs_nonneg (Real.log (1 + ε.val))]
    · linarith [le_abs_self (Real.log (1 + ε.val)), abs_nonneg (Real.log ε.val)]
  have hlower : (∫ θ : UnitAddCircle, 2 * Real.log ‖weight θ‖) ≤
      ∫ θ : UnitAddCircle, Real.log (‖weight θ‖ ^ 2 + ε.val) := by
    apply integral_mono_ae (integrable_log_weight.const_mul 2) hreg
    filter_upwards [ae_weight_ne_zero] with θ hθ
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hθ)
    have h := Real.log_le_log hp (le_add_of_nonneg_right ε.property.le)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  rw [integral_const_mul, integral_log_weight] at hlower
  linarith

theorem regularized_weight_pos :
    0 < ⨅ ε : {r : ℝ // 0 < r}, ENNReal.ofReal
      (Real.exp ((∫ θ : UnitAddCircle, Real.log (‖weight θ‖ ^ 2 + ε.val)) / 2)) :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) exp_neg_one_le_regularized_weight

end BishopOperators

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral resolvent formula for the logarithm

On the segment joining the identity to a strictly positive operator, integrating
the resolvent multiplied by the displacement gives the operator logarithm.
The integral of the squared resolvent gives the inverse operator.
-/

open MeasureTheory Set
open scoped Ring CStarAlgebra

noncomputable section

namespace HaagerupSchultz.LogResolvent

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The affine segment from the identity to `X`. -/
def segment (X : A) (t : ℝ) : A := 1 + t • (X - 1)

/-- The inverse of the affine segment from the identity to `X`. -/
def resolvent (X : A) (t : ℝ) : A := Ring.inverse (segment X t)

private def denominator (t x : ℝ) := 1 + t * (x - 1)

private theorem denominator_pos {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : 0 < x) :
    0 < denominator t x := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, denominator]
  · dsimp [denominator]
    nlinarith [mul_pos h hx, ht.2]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cfc_displacement (X : A) (hX : IsSelfAdjoint X) :
    cfc (fun x : ℝ => x - 1) X = X - 1 := by
  rw [cfc_sub (fun x : ℝ => x) (fun _ => 1) X, cfc_id' ℝ X hX, cfc_const_one ℝ X hX]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cfc_denominator (X : A) (hX : IsSelfAdjoint X) (t : ℝ) :
    cfc (denominator t) X = segment X t := by
  unfold denominator segment
  rw [cfc_const_add 1 (fun x : ℝ => t * (x-1)) X, cfc_const_mul t (fun x : ℝ => x-1) X,
    cfc_displacement X hX, map_one]

private theorem cfc_resolvent (X : A) (hX : IsStrictlyPositive X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    cfc (fun x : ℝ => (denominator t x)⁻¹) X = resolvent X t := by
  rw [cfc_inv (denominator t) X (fun _ hx => (denominator_pos ht (hX.spectrum_pos hx)).ne')
    (by unfold denominator; fun_prop) hX.isSelfAdjoint, cfc_denominator X hX.isSelfAdjoint]
  rfl

/-- Every point on the segment to a strictly positive operator is invertible. -/
theorem isUnit_segment (X : A) (hX : IsStrictlyPositive X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    IsUnit (segment X t) := by
  rw [← cfc_denominator X hX.isSelfAdjoint]
  exact (cfcUnits (denominator t) X (fun x hx => (denominator_pos ht (hX.spectrum_pos hx)).ne')
    (by unfold denominator; fun_prop) hX.isSelfAdjoint).isUnit

/-- The resolvent varies continuously on the entire closed parameter interval. -/
theorem continuousOn_resolvent (X : A) (hX : IsStrictlyPositive X) :
    ContinuousOn (resolvent X) (Icc 0 1) := by
  intro t ht
  have h : HasFDerivAt Ring.inverse _ (segment X t) :=
    hasFDerivAt_ringInverse (𝕜 := ℝ) (isUnit_segment X hX ht).unit
  exact (h.continuousAt.comp (show Continuous (segment X) by unfold segment; fun_prop).continuousAt).continuousWithinAt

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cfc_interval (X : A) (hX : IsSelfAdjoint X) (F : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ spectrum ℝ X)) :
    cfc (fun x => ∫ t in (0 : ℝ)..1, F t x) X = ∫ t in (0 : ℝ)..1, cfc (F t) X := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (spectrum.isCompact (𝕜 := ℝ) X)).exists_bound_of_continuousOn hc
  apply cfc_setIntegral measurableSet_Ioc F (fun _ => C) X
    (hc.mono (fun _ h => ⟨Ioc_subset_Icc_self h.1, h.2⟩)) _ (integrable_const C).hasFiniteIntegral hX
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x hx
  exact hC (t,x) ⟨Ioc_subset_Icc_self ht, hx⟩

private theorem cont_inv_denominator (X : A) (hX : IsStrictlyPositive X) :
    ContinuousOn (fun q : ℝ × ℝ => (denominator q.1 q.2)⁻¹) (Icc 0 1 ×ˢ spectrum ℝ X) :=
  (show Continuous (fun q : ℝ × ℝ => denominator q.1 q.2) by unfold denominator; fun_prop).continuousOn.inv₀
    (fun _ h => (denominator_pos h.1 (hX.spectrum_pos h.2)).ne')

private theorem integral_scalar_log {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..1, (x-1) * (denominator t x)⁻¹) = Real.log x := by
  have hd (t : ℝ) : HasDerivAt (fun s => denominator s x) (x-1) t := by
    simpa [denominator] using (((hasDerivAt_id t).mul_const (x-1)).const_add 1)
  have hf (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun s => Real.log (denominator s x)) ((x-1) * (denominator t x)⁻¹) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simpa [div_eq_mul_inv] using (hd t).log (denominator_pos ht hx).ne'
  have hi : IntervalIntegrable (fun t => (x-1) * (denominator t x)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul
    exact (show Continuous (fun t => denominator t x) by unfold denominator; fun_prop).continuousOn.inv₀
      (fun t ht => (denominator_pos ht hx).ne')
  simpa [denominator] using intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi

private theorem integral_scalar_inverse {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..1, ((denominator t x)⁻¹)^2) = x⁻¹ := by
  have hd (t : ℝ) : HasDerivAt (fun s => denominator s x) (x-1) t := by
    simpa [denominator] using (((hasDerivAt_id t).mul_const (x-1)).const_add 1)
  have hf (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun s => s / denominator s x) (((denominator t x)⁻¹)^2) t := by
    rw [uIcc_of_le zero_le_one] at ht
    convert (hasDerivAt_id t).div (hd t) (denominator_pos ht hx).ne' using 1 <;>
      simp [denominator, div_eq_mul_inv, ← inv_pow, Pi.mul_def, Pi.inv_def]
  have hi : IntervalIntegrable (fun t => ((denominator t x)⁻¹)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact ((show Continuous (fun t => denominator t x) by unfold denominator; fun_prop).continuousOn.inv₀
      (fun t ht => (denominator_pos ht hx).ne')).pow 2
  simpa [denominator] using intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi

/-- Integrating the resolvent of the affine segment gives the operator logarithm. -/
theorem log_eq_integral (X : A) (hX : IsStrictlyPositive X) :
    CFC.log X = ∫ t in (0 : ℝ)..1, (X-1) * resolvent X t := by
  let F := fun t x : ℝ => (x-1) * (denominator t x)⁻¹
  have hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ spectrum ℝ X) :=
    (continuous_snd.sub continuous_const).continuousOn.mul (cont_inv_denominator X hX)
  calc
    CFC.log X = cfc (fun x => ∫ t in (0 : ℝ)..1, F t x) X :=
      cfc_congr (fun x hx => (integral_scalar_log (hX.spectrum_pos hx)).symm)
    _ = ∫ t in (0 : ℝ)..1, cfc (F t) X := cfc_interval X hX.isSelfAdjoint F hc
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hi : ContinuousOn (fun x => (denominator t x)⁻¹) (spectrum ℝ X) :=
        (show Continuous (denominator t) by unfold denominator; fun_prop).continuousOn.inv₀
          (fun x hx => (denominator_pos ht (hX.spectrum_pos hx)).ne')
      change cfc (F t) X = (X-1) * resolvent X t
      rw [show F t = fun x : ℝ => (x-1) * (denominator t x)⁻¹ from rfl,
        cfc_mul (fun x : ℝ => x-1) _ X (by fun_prop) hi, cfc_displacement X hX.isSelfAdjoint,
        cfc_resolvent X hX ht]

/-- The squared resolvents on the affine segment integrate to the inverse of
the endpoint operator. -/
theorem integral_resolvent_sq (X : A) (hX : IsStrictlyPositive X) :
    (∫ t in (0 : ℝ)..1, resolvent X t ^ 2) = Ring.inverse X := by
  let F := fun t x : ℝ => ((denominator t x)⁻¹)^2
  have hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ spectrum ℝ X) :=
    (cont_inv_denominator X hX).pow 2
  calc
    _ = ∫ t in (0 : ℝ)..1, cfc (F t) X := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hi : ContinuousOn (fun x => (denominator t x)⁻¹) (spectrum ℝ X) :=
        (show Continuous (denominator t) by unfold denominator; fun_prop).continuousOn.inv₀
          (fun x hx => (denominator_pos ht (hX.spectrum_pos hx)).ne')
      change resolvent X t ^ 2 = cfc (F t) X
      rw [show F t = fun x : ℝ => ((denominator t x)⁻¹)^2 from rfl,
        cfc_pow _ _ X hi hX.isSelfAdjoint, cfc_resolvent X hX ht]
    _ = cfc (fun x => ∫ t in (0 : ℝ)..1, F t x) X := (cfc_interval X hX.isSelfAdjoint F hc).symm
    _ = cfc (fun x : ℝ => x⁻¹) X := cfc_congr (fun x hx => integral_scalar_inverse (hX.spectrum_pos hx))
    _ = Ring.inverse X := cfc_ringInverse_id X hX.isUnit hX.isSelfAdjoint

end HaagerupSchultz.LogResolvent

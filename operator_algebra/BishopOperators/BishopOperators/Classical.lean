import OAI.Analysis.IrrationalRotation.Model.ScalarMultiplier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The classical Bishop operator on complex L² of the unit circle with Haar volume.
The representative in [0,1) fixes the convention at the discontinuity. -/

noncomputable section

namespace BishopOperators

open MeasureTheory Filter
open scoped ENNReal

abbrev ClassicalSpace := Lp ℂ 2 (volume : Measure UnitAddCircle)

/-- The interval coordinate, regarded as a complex scalar. -/
def weight (x : UnitAddCircle) : ℂ := ((AddCircle.equivIco 1 0 x).val : ℂ)

theorem weight_measurable : Measurable weight :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable)

theorem norm_weight_le_one (x : UnitAddCircle) : ‖weight x‖ ≤ 1 := by
  have h := (AddCircle.equivIco 1 0 x).property
  simpa [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1] using
    (show ((AddCircle.equivIco 1 0 x).val : ℝ) ≤ 1 by simpa using h.2.le)

theorem weight_memLp : MemLp weight ∞ (volume : Measure UnitAddCircle) :=
  memLp_top_of_bound weight_measurable.aestronglyMeasurable 1
    (Eventually.of_forall norm_weight_le_one)

/-- The phase coordinate z = exp(2πiθ) on the unit circle. -/
def phaseCoordinate : Lp ℂ ∞ (volume : Measure UnitAddCircle) :=
  (memLp_top_of_bound (f := fun x : UnitAddCircle => (AddCircle.toCircle x : ℂ))
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Circle.norm_coe (AddCircle.toCircle x)).le)).toLp _

/-- Pullback by t ↦ t + α. -/
def rotate (α : UnitAddCircle) : ClassicalSpace →L[ℂ] ClassicalSpace :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + α) (measurePreserving_add_right volume α)).toContinuousLinearMap

/-- Weighted rotation f(t) ↦ t f(t+α) on equivalence classes modulo null sets. -/
def bishop (α : UnitAddCircle) : ClassicalSpace →L[ℂ] ClassicalSpace :=
  OAI.Invariant233.L2Multiplication.multiplier (weight_memLp.toLp weight) * rotate α

theorem bishop_apply_ae (α : UnitAddCircle) (f : ClassicalSpace) :
    bishop α f =ᵐ[volume] fun x => weight x * f (x + α) := by
  have hmul : OAI.Invariant233.L2Multiplication.multiplier (weight_memLp.toLp weight) (rotate α f)
      =ᵐ[volume] fun x => ((weight_memLp.toLp weight) x) • ((rotate α f) x) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder _ _
  filter_upwards [hmul, weight_memLp.coeFn_toLp,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume α)] with x hm hw hr
  change (rotate α f) x = f (x + α) at hr
  change OAI.Invariant233.L2Multiplication.multiplier _ (rotate α f) x = _
  rw [hm, hw, hr, smul_eq_mul]

end BishopOperators

import BishopOperators.Classical
import HaagerupSchultz.Projection
import OAI.Analysis.IrrationalRotation.Analysis.ScalarMultiplier

/-! The usual half-open interval model of the classical Bishop operator,
with the fractional-part pointwise action and the complete ambient commutant. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233 L2Multiplication
open scoped ENNReal

namespace BishopOperators

/-- The half-open unit interval equipped with the restriction of Lebesgue measure. -/
abbrev IntervalPoint : Type := Ico (0 : ℝ) 1

instance : MeasureSpace IntervalPoint := Measure.Subtype.measureSpace

/-- Complex square-integrable functions on the half-open unit interval. -/
abbrev IntervalSpace := Lp ℂ 2 (volume : Measure IntervalPoint)

/-- The canonical measurable bijection from the half-open interval to the circle. -/
def intervalCircle : IntervalPoint ≃ᵐ UnitAddCircle where
  toFun x := ((x : ℝ) : UnitAddCircle)
  invFun θ := ⟨(AddCircle.equivIco 1 0 θ).val, by simpa using (AddCircle.equivIco 1 0 θ).property⟩
  left_inv x := by
    apply Subtype.ext
    change ↑((AddCircle.equivIco 1 0) (((x : ℝ) : UnitAddCircle))) = (x : ℝ)
    exact congrArg (fun y : Ico (0 : ℝ) (0 + 1) => (y : ℝ)) (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
      (x := (x : ℝ)) (by simp))
  right_inv θ := AddCircle.coe_equivIco
  measurable_toFun := AddCircle.measurable_mk'.comp measurable_subtype_coe
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem measurePreserving_intervalCircle : MeasurePreserving intervalCircle volume volume := by
  have h : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle))
      (volume.restrict (Ico (0 : ℝ) 1)) volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa using AddCircle.measurePreserving_mk (1 : ℝ) 0
  exact h.comp (measurePreserving_subtype_coe measurableSet_Ico)

/-- Unitary pullback of circle functions to their half-open interval representatives. -/
def intervalUnitary : ClassicalSpace ≃ₗᵢ[ℂ] IntervalSpace := by
  let U : ClassicalSpace →ₗᵢ[ℂ] IntervalSpace :=
    Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_intervalCircle
  let hV := MeasurePreserving.symm intervalCircle measurePreserving_intervalCircle
  let V : IntervalSpace →ₗᵢ[ℂ] ClassicalSpace :=
    Lp.compMeasurePreservingₗᵢ ℂ _ hV
  refine LinearIsometryEquiv.ofSurjective U ?_
  intro f
  refine ⟨V f, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (V f) measurePreserving_intervalCircle,
    measurePreserving_intervalCircle.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hV)]
    with x h₁ h₂
  change U (V f) x = V f (intervalCircle x) at h₁
  change V f (intervalCircle x) = f (intervalCircle.symm (intervalCircle x)) at h₂
  simpa only [MeasurableEquiv.symm_apply_apply] using h₁.trans h₂

theorem intervalUnitary_coe (f : ClassicalSpace) :
    intervalUnitary f =ᵐ[volume] fun x => f (intervalCircle x) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_intervalCircle

/-- Addition modulo one written with the ordinary real fractional part. -/
def intervalRotation (a : ℝ) (x : IntervalPoint) : IntervalPoint :=
  ⟨Int.fract ((x : ℝ) + a), Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem intervalCircle_rotation (a : ℝ) (x : IntervalPoint) :
    intervalCircle (intervalRotation a x) = intervalCircle x + (a : UnitAddCircle) := by
  have h : intervalCircle.symm (intervalCircle x + (a : UnitAddCircle)) = intervalRotation a x := by
    apply Subtype.ext
    change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk ((x : ℝ) + a)) : ℝ) = Int.fract ((x : ℝ) + a)
    simpa only [div_one, mul_one] using AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) ((x : ℝ) + a)
  exact (congrArg intervalCircle h).symm.trans (intervalCircle.apply_symm_apply _)

theorem measurePreserving_intervalRotation (a : ℝ) :
    MeasurePreserving (intervalRotation a) volume volume := by
  have h := (MeasurePreserving.symm intervalCircle measurePreserving_intervalCircle).comp
    ((measurePreserving_add_right (volume : Measure UnitAddCircle) (a : UnitAddCircle)).comp
      measurePreserving_intervalCircle)
  convert h using 1
  funext x
  exact intervalCircle.injective (by simp [Function.comp_apply, intervalCircle_rotation])

private theorem intervalWeight_memLp : MemLp (fun x : IntervalPoint => ((x : ℝ) : ℂ)) ∞ volume :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp continuous_subtype_val).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.property.1]
      exact x.property.2.le)

/-- The bounded weighted composition operator on L²[0,1) given by
multiplication by the independent variable following rotation by a modulo one. -/
def intervalBishop (a : ℝ) : IntervalSpace →L[ℂ] IntervalSpace :=
  multiplier (intervalWeight_memLp.toLp _) *
    (Lp.compMeasurePreservingₗᵢ ℂ (intervalRotation a) (measurePreserving_intervalRotation a)).toContinuousLinearMap

/-- The classical pointwise formula, in the form appropriate to L² equivalence classes. -/
theorem intervalBishop_apply_ae (a : ℝ) (f : IntervalSpace) :
    intervalBishop a f =ᵐ[volume] fun x => ((x : ℝ) : ℂ) * f (intervalRotation a x) := by
  let R : IntervalSpace →ₗᵢ[ℂ] IntervalSpace :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_intervalRotation a)
  filter_upwards [multiplier_coe (intervalWeight_memLp.toLp _) (R f), intervalWeight_memLp.coeFn_toLp,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_intervalRotation a)] with x h₁ h₂ h₃
  change R f x = f (intervalRotation a x) at h₃
  change multiplier (intervalWeight_memLp.toLp _) (R f) x = _
  rw [h₁, h₂, h₃, smul_eq_mul]

/-- The concrete fractional-part operator is unitarily equivalent to the circle model. -/
theorem intervalUnitary_conj_bishop (a : ℝ) :
    intervalUnitary.conjStarAlgEquiv (bishop a) = intervalBishop a := by
  apply ContinuousLinearMap.ext
  intro f
  let g := intervalUnitary.symm f
  have hfg : f = intervalUnitary g := (intervalUnitary.apply_symm_apply f).symm
  rw [hfg]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  have hp := measurePreserving_intervalCircle.quasiMeasurePreserving
  have hR := (measurePreserving_intervalRotation a).quasiMeasurePreserving
  filter_upwards [intervalUnitary_coe (bishop a g), hp.ae_eq_comp (bishop_apply_ae a g),
    intervalBishop_apply_ae a (intervalUnitary g), hR.ae_eq_comp (intervalUnitary_coe g)]
    with x hC ht hI hmap
  change bishop a g (intervalCircle x) = weight (intervalCircle x) * g (intervalCircle x + a) at ht
  change intervalUnitary g (intervalRotation a x) = g (intervalCircle (intervalRotation a x)) at hmap
  have hw : weight (intervalCircle x) = ((x : ℝ) : ℂ) := by
    unfold weight
    rw [show intervalCircle x = ((x : ℝ) : UnitAddCircle) from rfl,
      AddCircle.equivIco_coe_eq (by simp)]
  rw [hC, ht, hw, hI, hmap, intervalCircle_rotation]

/-- A circle-model half-space yields a half-space for the independent
fractional-part operator, invariant under its entire ambient commutant. -/
theorem interval_halfSpace_of_circle (a : ℝ)
    (h : ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop a) K) :
    ∃ K : Submodule ℂ IntervalSpace, IsClosed (K : Set IntervalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (intervalBishop a) K := by
  obtain ⟨K, hc, hd, hd', hi⟩ := h
  let e := intervalUnitary
  let J := K.map e.toLinearEquiv.toLinearMap
  have infdim (W : Submodule ℂ ClassicalSpace) (hw : ¬ FiniteDimensional ℂ W) :
      ¬ FiniteDimensional ℂ (W.map e.toLinearEquiv.toLinearMap) := by
    intro hfin
    let f := e.toLinearEquiv.submoduleMap W
    exact hw (FiniteDimensional.of_injective f.toLinearMap f.injective)
  refine ⟨J, e.toHomeomorph.isClosedMap K hc, infdim K hd, ?_, ?_⟩
  · change ¬ FiniteDimensional ℂ (K.map e.toLinearEquiv.toLinearMap)ᗮ
    rw [← K.map_orthogonal_equiv e]
    exact infdim Kᗮ hd'
  · intro A hcomm y hy
    obtain ⟨x, hx, rfl⟩ := hy
    let B := e.conjStarAlgEquiv.symm A
    have hBT : Commute B (bishop a) := by
      rw [← intervalUnitary_conj_bishop a] at hcomm
      change Commute A (e.conjStarAlgEquiv (bishop a)) at hcomm
      simpa only [StarAlgEquiv.symm_apply_apply] using hcomm.map e.conjStarAlgEquiv.symm
    refine ⟨B x, hi B hBT x hx, ?_⟩
    change e (e.conjStarAlgEquiv.symm A x) = A (e x)
    rw [LinearIsometryEquiv.symm_conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.apply_symm_apply]

end BishopOperators

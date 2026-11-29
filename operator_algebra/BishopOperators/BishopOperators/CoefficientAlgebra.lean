import BishopOperators.RegularizedTrace
import BishopOperators.RotationAlgebra
import BishopOperators.RotationUnitary
import BishopOperators.Upstream.VacuumTrace
import HaagerupSchultz.SpectralTrace

/-! Continuous interval coefficients act by bounded measurable multiplication
in the base coordinate. They give a unital star homomorphism into the actual
rotation algebra in the phase representation. -/

noncomputable section

namespace BishopOperators

open MeasureTheory Filter OAI.Invariant233.L2Multiplication
open scoped ENNReal HaagerupSchultz

private theorem intervalValue_measurable : Measurable intervalValue :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable).subtype_mk

private theorem pullback_memLp (f : C(unitInterval, ℂ)) :
    MemLp (fun t => f (intervalValue t)) ∞ (volume : Measure UnitAddCircle) :=
  memLp_top_of_bound (f.continuous.measurable.comp intervalValue_measurable).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun x => f.norm_coe_le_norm (intervalValue x))

/-- Bounded scalar multiplier obtained from a continuous function of the interval coordinate. -/
def intervalSymbol (f : C(unitInterval, ℂ)) : Lp ℂ ∞ (volume : Measure UnitAddCircle) :=
  (pullback_memLp f).toLp _

private def coeffOp (f : C(unitInterval, ℂ)) : ClassicalSpace →L[ℂ] ClassicalSpace :=
  multiplier (intervalSymbol f)

private theorem coeffOp_ae (f : C(unitInterval, ℂ)) (ξ : ClassicalSpace) :
    coeffOp f ξ =ᵐ[volume] fun x => f (intervalValue x) * ξ x := by
  filter_upwards [multiplier_coe (intervalSymbol f) ξ, (pullback_memLp f).coeFn_toLp] with x hx hg
  exact hx.trans (congrArg (fun a : ℂ => a * ξ x) hg)

private theorem coeffOp_const (c : ℂ) :
    coeffOp (ContinuousMap.const _ c) = c • (1 : ClassicalSpace →L[ℂ] ClassicalSpace) := by
  ext1 ξ
  apply Lp.ext
  filter_upwards [coeffOp_ae (ContinuousMap.const _ c) ξ, Lp.coeFn_smul c ξ] with x hx hs
  exact hx.trans hs.symm

private def coeffHom : C(unitInterval, ℂ) →⋆ₐ[ℂ] (ClassicalSpace →L[ℂ] ClassicalSpace) where
  toFun := coeffOp
  map_zero' := by
    ext1 ξ
    apply Lp.ext
    filter_upwards [coeffOp_ae 0 ξ, Lp.coeFn_zero ℂ 2 (volume : Measure UnitAddCircle)] with x h h0
    exact h.trans ((zero_mul _).trans h0.symm)
  map_one' := by simpa using coeffOp_const 1
  commutes' c := coeffOp_const c
  map_add' f g := by
    ext1 ξ
    apply Lp.ext
    filter_upwards [coeffOp_ae (f+g) ξ, coeffOp_ae f ξ, coeffOp_ae g ξ,
      Lp.coeFn_add (coeffOp f ξ) (coeffOp g ξ)] with x hfg hf hg ha
    change coeffOp (f+g) ξ x = (coeffOp f ξ + coeffOp g ξ) x
    rw [hfg, ha]
    change (f (intervalValue x) + g (intervalValue x)) * ξ x = coeffOp f ξ x + coeffOp g ξ x
    rw [hf, hg, add_mul]
  map_mul' f g := by
    ext1 ξ
    apply Lp.ext
    filter_upwards [coeffOp_ae (f*g) ξ, coeffOp_ae f (coeffOp g ξ), coeffOp_ae g ξ]
      with x hfg hf hg
    change coeffOp (f*g) ξ x = coeffOp f (coeffOp g ξ) x
    rw [hfg, hf, hg, ← mul_assoc]
    rfl
  map_star' f := by
    have hsym : intervalSymbol (star f) = star (intervalSymbol f) := by
      apply Lp.ext
      filter_upwards [(pullback_memLp (star f)).coeFn_toLp, (pullback_memLp f).coeFn_toLp,
        Lp.coeFn_star (intervalSymbol f)] with x hs h hx
      exact hs.trans ((congrArg star h).symm.trans hx.symm)
    exact (congrArg (multiplier (E := ℂ)) hsym).trans (multiplier_star _)

private def liftHom {Y V : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] :
    (V →L[ℂ] V) →⋆ₐ[ℂ] (Lp V 2 μ →L[ℂ] Lp V 2 μ) where
  toFun A := A.compLpL 2 μ
  map_zero' := by
    ext1 ξ
    apply Lp.ext
    exact ((0 : V →L[ℂ] V).coeFn_compLpL ξ).trans (Lp.coeFn_zero V 2 μ).symm
  map_one' := by
    ext1 ξ
    apply Lp.ext
    exact (1 : V →L[ℂ] V).coeFn_compLpL ξ
  map_add' := ContinuousLinearMap.add_compLpL
  map_mul' A B := by
    ext1 ξ
    apply Lp.ext
    filter_upwards [(A*B).coeFn_compLpL ξ, A.coeFn_compLpL (B.compLpL 2 μ ξ), B.coeFn_compLpL ξ]
      with x hab ha hb
    exact hab.trans ((congrArg A hb).symm.trans ha.symm)
  commutes' c := by
    ext1 ξ
    apply Lp.ext
    exact ((algebraMap ℂ (V →L[ℂ] V) c).coeFn_compLpL ξ).trans (Lp.coeFn_smul c ξ).symm
  map_star' A := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro ξ η
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.adjoint.coeFn_compLpL ξ, A.coeFn_compLpL η] with x hs ha
    rw [hs, ha]
    exact A.adjoint_inner_left (η x) (ξ x)

/-- The concrete unital representation of continuous interval coefficients. -/
def intervalRepresentation (α : UnitAddCircle) :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] rotationAlgebra α :=
  ((liftHom (V := ClassicalSpace) (volume : Measure UnitAddCircle)).comp coeffHom).codRestrict
    (rotationAlgebra α).toStarSubalgebra (fun f => baseMultiplierLift_mem α (intervalSymbol f))

theorem intervalRepresentation_apply (α : UnitAddCircle) (g : C(unitInterval, ℂ)) :
    ((intervalRepresentation α g : rotationAlgebra α) : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) =
      baseMultiplierLift (intervalSymbol g) := rfl

theorem intervalRepresentation_coordinate (α : UnitAddCircle) :
    ((intervalRepresentation α intervalCoefficient : rotationAlgebra α) :
      LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) = baseMultiplierLift (weight_memLp.toLp weight) :=
  rfl

/-- The constant section with value the constant vector 1 on the base circle. -/
def phaseVacuum : LiftedClassicalSpace :=
  Lp.const 2 volume (Lp.const 2 (volume : Measure UnitAddCircle) (1 : ℂ))

/-- On every continuous function of the interval coordinate, the vacuum
vector state is exactly Haar integration on the base. -/
theorem vacuum_intervalRepresentation (α : UnitAddCircle) (g : C(unitInterval, ℂ)) :
    OAI.Invariant233.vectorTrace phaseVacuum (intervalRepresentation α g) =
      ∫ x : UnitAddCircle, g (intervalValue x) := by
  let v : ClassicalSpace := Lp.const 2 volume (1 : ℂ)
  have hbase : inner ℂ v (coeffOp g v) = ∫ x : UnitAddCircle, g (intervalValue x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 (volume : Measure UnitAddCircle) (1 : ℂ), coeffOp_ae g v]
      with x hx hg
    change v x = 1 at hx
    simp [hg, hx, RCLike.inner_apply]
  change inner ℂ phaseVacuum ((coeffOp g).compLpL 2 volume phaseVacuum) = _
  rw [L2.inner_def]
  calc
    _ = ∫ _θ : UnitAddCircle, inner ℂ v (coeffOp g v) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 (volume : Measure UnitAddCircle) v,
        (coeffOp g).coeFn_compLpL phaseVacuum] with θ hv hg
      change phaseVacuum θ = v at hv
      rw [hg, hv]
    _ = _ := by simp [hbase, Measure.real]

/-- The regularized trace identity for the concrete phase lift follows from
agreement of the trace with its vacuum vector state on interval coefficients. -/
theorem bishop_regularizedTrace_of_vacuum (α : UnitAddCircle)
    (τ : OAI.Invariant233.TracialState (rotationAlgebra α))
    (hτ : ∀ g : C(unitInterval, ℂ),
      τ (intervalRepresentation α g) = OAI.Invariant233.vectorTrace phaseVacuum
        (intervalRepresentation α g))
    (ε : {r : ℝ // 0 < r}) :
    let L : rotationAlgebra α := ⟨phaseLift (bishop α) phaseCoordinate, phaseLift_bishop_mem α⟩
    (τ (CFC.log (star L * L + ε.val • (1 : rotationAlgebra α)))).re =
      ∫ x : UnitAddCircle, Real.log (‖weight x‖ ^ 2 + ε.val) := by
  let U : unitary (rotationAlgebra α) :=
    ⟨⟨phaseLift (rotate α) phaseCoordinate, phaseLift_rotate_mem α⟩, phaseLift_rotate_unitary α⟩
  apply regularizedTrace_bishop (intervalRepresentation α) τ U _ _ ε
  · intro g
    rw [hτ, vacuum_intervalRepresentation]
    exact (integral_re ((pullback_memLp g).integrable le_top)).symm
  · apply Subtype.ext
    exact phaseLift_bishop_eq α

/-- The canonical trace, from the usual faithful tracial vacuum hypothesis
on the generated von Neumann algebra. -/
def rotationTrace (α : UnitAddCircle)
    (h : OAI.Invariant233.IsFaithfulTracialVector (rotationAlgebra α) phaseVacuum) :
    OAI.Invariant233.TracialState (rotationAlgebra α) :=
  Upstream.tracialStateOfVector h

/-- No regularized trace formula is assumed for the canonical vector trace. -/
theorem rotationTrace_log_weight (α : UnitAddCircle)
    (h : OAI.Invariant233.IsFaithfulTracialVector (rotationAlgebra α) phaseVacuum)
    (ε : {r : ℝ // 0 < r}) :
    let L : rotationAlgebra α := ⟨phaseLift (bishop α) phaseCoordinate, phaseLift_bishop_mem α⟩
    (rotationTrace α h (CFC.log (star L * L + ε.val • (1 : rotationAlgebra α)))).re =
      ∫ x : UnitAddCircle, Real.log (‖weight x‖ ^ 2 + ε.val) :=
  bishop_regularizedTrace_of_vacuum α (rotationTrace α h) (fun _ => rfl) ε

end BishopOperators

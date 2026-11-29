import BishopOperators.FourierModelBase
import BishopOperators.CoefficientAlgebra
import OAI.Analysis.IrrationalRotation.Rotation.Rotation

/-! Fourier coefficients identify the phase-lift representation, including its
vacuum vector, with the concrete irrational-rotation representation. -/

noncomputable section

open MeasureTheory OAI.Invariant233 L2Multiplication
open scoped ENNReal

namespace BishopOperators

/-- The Fourier transform in the base variable of the phase model. -/
def fourierModel : LiftedClassicalSpace ≃ₗᵢ[ℂ] Rotation.Hilbert :=
  fibreUnitary volume baseFourier

theorem fourierModel_ae (f : LiftedClassicalSpace) :
    fourierModel f =ᵐ[volume] fun x => baseFourier (f x) :=
  fibreUnitary_ae volume baseFourier f

theorem fourierModel_base :
    fourierModel.conjStarAlgEquiv (baseMultiplierLift phaseCoordinate) = Rotation.U := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := fourierModel.surjective u
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  filter_upwards [fourierModel_ae (baseMultiplierLift phaseCoordinate f),
    (multiplier (E := ℂ) phaseCoordinate).coeFn_compLpL f,
    Rotation.U_coordinates_ae (fourierModel f), fourierModel_ae f] with x hl hb hr hf
  apply lp.ext
  funext k
  change fourierModel (baseMultiplierLift phaseCoordinate f) x k = Rotation.U (fourierModel f) x k
  rw [hl, hr k, hf]
  change (baseMultiplierLift phaseCoordinate f) x = multiplier phaseCoordinate (f x) at hb
  rw [hb, baseFourier_character]

theorem fourierModel_rotation (θ : ℝ) :
    fourierModel.conjStarAlgEquiv (phaseLift (rotate (θ : UnitAddCircle)) phaseCoordinate) =
      Rotation.V θ := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := fourierModel.surjective u
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  filter_upwards [fourierModel_ae (phaseLift (rotate (θ : UnitAddCircle)) phaseCoordinate f),
    phaseLift_coe (rotate (θ : UnitAddCircle)) phaseCoordinate f, phaseCoordinate_eq_ae,
    Rotation.representation_coordinates_ae θ Rotation.character (fourierModel f),
    fourierModel_ae f] with x hl hb hz hr hf
  apply lp.ext
  funext k
  change fourierModel (phaseLift (rotate (θ : UnitAddCircle)) phaseCoordinate f) x k =
    Rotation.representation θ Rotation.character (fourierModel f) x k
  rw [hl, hb, map_smul, hr k, hf]
  change phaseCoordinate x * baseFourier (rotate (θ : UnitAddCircle) (f x)) k = _
  rw [baseFourier_rotate, hz, ← mul_assoc]
  simp only [Rotation.action, Rotation.character, fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourierModel_vacuum : fourierModel phaseVacuum = Rotation.vacuum := by
  apply Lp.ext
  filter_upwards [fourierModel_ae phaseVacuum,
    Lp.coeFn_const 2 (volume : Measure UnitAddCircle)
      (Lp.const 2 (volume : Measure UnitAddCircle) (1 : ℂ)),
    Lp.coeFn_const 2 circleMeasure (lp.single 2 (0 : ℤ) (1 : ℂ) : Rotation.Fiber)] with x hl hf hr
  change phaseVacuum x = Lp.const 2 _ (1 : ℂ) at hf
  change Rotation.vacuum x = _ at hr
  rw [hl, hf, hr, baseFourier_const_one]
  rfl

end BishopOperators

import BishopOperators.FactorTransport
import BishopOperators.FourierModel
import BishopOperators.GeneratorDensity
import OAI.Analysis.IrrationalRotation.Rotation.RotationDiffuse

/-! The finite factor and its vacuum state in the actual phase representation
of the classical Bishop operator at an irrational angle. -/

namespace BishopOperators

open OAI.Invariant233

set_option maxHeartbeats 1800000 in
/-- Fourier transform in the base variable identifies the full concrete von Neumann
algebra with the two-generator irrational rotation algebra in its standard model. -/
theorem fourierModel_mem_rotationAlgebra (a : ℝ) (A : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) :
    fourierModel.conjStarAlgEquiv A ∈ Rotation.algebra a ↔
      A ∈ rotationAlgebra (a : UnitAddCircle) := by
  rw [rotationAlgebra_eq_pair]
  let s : Set (LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) :=
    {baseMultiplierLift phaseCoordinate, phaseLift (rotate (a : UnitAddCircle)) phaseCoordinate}
  have himage : fourierModel.conjStarAlgEquiv '' s = {Rotation.U, Rotation.V a} := by
    simp only [s, Set.image_insert_eq, Set.image_singleton, fourierModel_base, fourierModel_rotation]
  change _ ∈ vonNeumannGenerated ({Rotation.U, Rotation.V a} : Set _) ↔ A ∈ vonNeumannGenerated s
  rw [← himage]
  exact mem_generated_conj_iff fourierModel s A

/-- The phase-lift algebra of an irrational Bishop operator is a diffuse factor.
Its normalized faithful trace is the vector state of the constant vacuum. -/
theorem irrational_rotation_factor (a : ℝ) (ha : Irrational a) :
    IsTypeII1FactorWithVector (rotationAlgebra (a : UnitAddCircle)) phaseVacuum := by
  apply factorVector_of_unitary fourierModel _ (Rotation.algebra a) _ (fourierModel_mem_rotationAlgebra a)
  rw [fourierModel_vacuum]
  exact Rotation.algebra_isTypeII1FactorWithVector a ha

end BishopOperators

import BishopOperators.BishopNormalSymbolCalculus
import HaagerupSchultz.VacuumSpectralMeasure

/-! Scalar spectral law at the vacuum of the logarithm of an exterior
translate of the constant-weight rotation. -/

noncomputable section

open MeasureTheory Filter OAI.Invariant233 HaagerupSchultz
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

private theorem vacuum_law_of_integrals {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (q : ℂ → ℝ) (hq : Measurable q)
    (h : ∀ g : ℝ → ℝ, Continuous g → (vectorTrace Ω (NormalSymbol.test g L)).re = ∫ w, g (q w) ∂μ) :
    vacuumSpectralMeasure Ω L hL = μ.map q := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : ℝ → ℝ := f
  have hg : Continuous g := f.continuous
  change (∫ t, g t ∂vacuumSpectralMeasure Ω L hL) = ∫ t, g t ∂μ.map q
  rw [integral_vacuumSpectralMeasure Ω L hL g hg, integral_map hq.aemeasurable hg.aestronglyMeasurable]
  exact h g hg

private def normalShift (a : UnitAddCircle) (R : ℝ) (z : ℂ) : PhaseOperator :=
  (R : ℂ) • phaseLift (rotate a) phaseCoordinate - z • 1

private def normalPair (a : UnitAddCircle) (R : ℝ) (z : ℂ) : NormalSymbol.Pair :=
  algebraMap ℂ _ z - (R : ℂ) • NormalSymbol.rotation a

private theorem normalPair_symbol (a : UnitAddCircle) (R : ℝ) (z : ℂ) (x : UnitAddCircle) :
    (normalPair a R z).2 x = z - (R : ℂ) * (AddCircle.toCircle x : ℂ) := rfl

private theorem normalPair_log (a : UnitAddCircle) (R : ℝ) (z : ℂ) :
    normalizedLogPower (normalPair a R z).1 1 = normalizedLogPower (normalShift a R z) 1 := by
  have h : (normalPair a R z).1 = -(normalShift a R z) := by
    change algebraMap ℂ PhaseOperator z - (R : ℂ) • phaseLift (rotate a) phaseCoordinate = -(_ - _)
    rw [neg_sub, Algebra.algebraMap_eq_smul_one]
  rw [h, normalizedLogPower_neg]

private theorem normalShift_test (a : UnitAddCircle) {R : ℝ} (hR : 0 ≤ R) (z : ℂ) (hz : R < ‖z‖)
    [Nontrivial LiftedClassicalSpace] (g : ℝ → ℝ) (hg : Continuous g) :
    (vectorTrace phaseVacuum (NormalSymbol.test g (normalizedLogPower (normalShift a R z) 1))).re =
      ∫ w, g (Real.log ‖z-w‖) ∂angularProbability R := by
  let X := normalPair a R z
  have hX : X ∈ normalSymbolAlgebra := normalSymbolAlgebra.sub_mem (normalSymbolAlgebra.algebraMap_mem z)
    (normalSymbolAlgebra.smul_mem (NormalSymbol.rotation_mem a) _)
  have hU : IsUnit X := NormalSymbol.translate_isUnit a hR z hz
  rw [← normalPair_log a R z]
  calc
    _ = ∫ x, g (Real.log ‖X.2 x‖) := NormalSymbol.test_log_vacuum X hX hU g hg
    _ = ∫ w, g (Real.log ‖z-w‖) ∂angularProbability R := by
      have hq : Measurable (fun w : ℂ => Real.log ‖z-w‖) := by fun_prop
      exact (angularProbability_integral_phase R (fun w : ℂ => g (Real.log ‖z-w‖))
        (hg.measurable.comp hq)).symm

/-- The vacuum spectral measure of the logarithm of every exterior shift of
 the normal model is the angular measure pushed forward by log distance. -/
theorem normal_shift_vacuum_law (a : UnitAddCircle) {R : ℝ} (hR : 0 ≤ R)
    (z : ℂ) (hz : R < ‖z‖) [Nontrivial LiftedClassicalSpace] :
    let S := (R : ℂ) • phaseLift (rotate a) phaseCoordinate - z • (1 : PhaseOperator)
    vacuumSpectralMeasure phaseVacuum (normalizedLogPower S 1) (normalizedLogPower_selfAdjoint S 1) =
      (angularProbability R).map (fun w => Real.log ‖z - w‖) :=
  vacuum_law_of_integrals phaseVacuum _ (normalizedLogPower_selfAdjoint (normalShift a R z) 1)
    (angularProbability R) _ (by fun_prop) (normalShift_test a hR z hz)

end BishopOperators

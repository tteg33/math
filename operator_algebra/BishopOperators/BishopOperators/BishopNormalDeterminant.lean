import BishopOperators.BishopNormalSymbolCalculus

noncomputable section

open MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal HaagerupSchultz

namespace BishopOperators

private theorem represented_regularized (a : UnitAddCircle) (τ : TracialState (rotationAlgebra a))
    (hτ : ∀ A : rotationAlgebra a, τ A = vectorTrace phaseVacuum A)
    (B : rotationAlgebra a) (X : NormalSymbol.Pair) (hX : X ∈ normalSymbolAlgebra)
    (hb : (B : PhaseOperator) = X.1) (ε : ℝ) (hε : 0 < ε) :
    (τ (CFC.log (star B * B + ε • 1))).re =
      ∫ x : UnitAddCircle, Real.log (‖X.2 x‖^2+ε) := by
  let φ : rotationAlgebra a →⋆ₐ[ℂ] PhaseOperator := (rotationAlgebra a).toStarSubalgebra.subtype
  have hφ : φ B = X.1 := hb
  rw [hτ]
  change (vectorTrace phaseVacuum (φ (CFC.log (star B * B + ε • 1)))).re = _
  rw [Upstream.regularizedLog_map φ B ε hε,hφ]
  exact NormalSymbol.regularized_vacuum X hX ε hε

set_option maxHeartbeats 1000000 in
private theorem normal_shift_regularized_vacuum (a : UnitAddCircle) (τ : TracialState (rotationAlgebra a))
    (hτ : ∀ A : rotationAlgebra a, τ A = vectorTrace phaseVacuum A) (R : ℝ) (z : ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    let U : rotationAlgebra a := ⟨_, phaseLift_rotate_mem a⟩
    let B := (R : ℂ) • U - algebraMap ℂ _ z
    (τ (CFC.log (star B * B + ε • 1))).re =
      ∫ w, Real.log (‖w-z‖ ^ 2 + ε) ∂angularProbability R := by
  let X : NormalSymbol.Pair := (R : ℂ) • NormalSymbol.rotation a - algebraMap ℂ _ z
  have hX : X ∈ normalSymbolAlgebra := normalSymbolAlgebra.sub_mem
    (normalSymbolAlgebra.smul_mem (NormalSymbol.rotation_mem a) _) (normalSymbolAlgebra.algebraMap_mem _)
  let U : rotationAlgebra a := ⟨_,phaseLift_rotate_mem a⟩
  let B := (R : ℂ) • U - algebraMap ℂ _ z
  have hb : (B : PhaseOperator) = X.1 := rfl
  have hf (x : UnitAddCircle) : X.2 x = (R : ℂ) * (AddCircle.toCircle x : ℂ) - z := rfl
  change (τ (CFC.log (star B * B + ε • 1))).re = _
  rw [represented_regularized a τ hτ B X hX hb ε hε, angularProbability_integral_phase R _ (by fun_prop)]
  exact integral_congr_ae (.of_forall fun x => congrArg (fun t : ℂ => Real.log (‖t‖^2+ε)) (hf x))

/-- The determinant of every shift of the constant-weight normal rotation,
including shifts on its spectral circle. -/
theorem normal_shifted_determinant (a : UnitAddCircle) (τ : TracialState (rotationAlgebra a))
    (hτ : ∀ A : rotationAlgebra a, τ A = vectorTrace phaseVacuum A) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    let U : rotationAlgebra a := ⟨_, phaseLift_rotate_mem a⟩
    fugledeKadisonDeterminant τ ((R : ℂ) • U - algebraMap ℂ _ z) = ENNReal.ofReal (max R ‖z‖) := by
  apply Eq.trans _ (angularProbability_potential R hR z)
  unfold fugledeKadisonDeterminant potentialAt
  congr 1
  funext ε
  rw [normal_shift_regularized_vacuum a τ hτ R z ε.val ε.property]

end BishopOperators

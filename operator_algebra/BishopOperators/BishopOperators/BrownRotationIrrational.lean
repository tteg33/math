import BishopOperators.BrownRotationLaw
import BishopOperators.RadialMonotonicity
import BishopOperators.IrrationalGrowth

/-!
# Brown measure of the irrational Bishop lift

Combining the central determinant, the exterior determinant, the upper bound
on the spectral radius, and radial monotonicity identifies the Brown measure
with normalized angular probability on the circle of radius exp(-1).
-/

noncomputable section

open MeasureTheory OAI.Invariant233
open scoped ENNReal HaagerupSchultz

namespace BishopOperators

/-- In the rotation algebra equipped with its vacuum trace, the Brown measure
of the phase lift of an irrational Bishop operator is uniform on the circle
of radius exp(-1). -/
theorem bishop_irrational_brown_measure (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hv : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a) :
    IsBrownMeasure τ (⟨_, phaseLift_bishop_mem (θ : UnitAddCircle)⟩ : rotationAlgebra (θ : UnitAddCircle))
      (angularProbability (Real.exp (-1))) := by
  let M := rotationAlgebra (θ : UnitAddCircle)
  let : Nontrivial M := nontrivial_of_tracialState τ
  let : PartialOrder M := CStarAlgebra.spectralOrder M
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let T : M := ⟨_, phaseLift_bishop_mem (θ : UnitAddCircle)⟩
  have hg := bishop_tracial_gauge (θ : UnitAddCircle) τ hv
  exact angularProbability_isBrownMeasure_of_monotone τ T hg (Real.exp_pos _)
    (bishop_determinant_of_vacuum _ τ (fun g => hv _)) (spectralRadius_phase_bishop_le θ hθ)
    (Radial.monotoneOn_determinant τ T hg)

/-- The whole shifted Fuglede–Kadison determinant is explicit, also on
the boundary circle where the logarithmic kernel is singular. -/
theorem bishop_irrational_shifted_determinant (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hv : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a) (z : ℂ) :
    fugledeKadisonDeterminant τ
      ((⟨_, phaseLift_bishop_mem (θ : UnitAddCircle)⟩ : rotationAlgebra (θ : UnitAddCircle)) -
        algebraMap ℂ _ z) = ENNReal.ofReal (max (Real.exp (-1)) ‖z‖) :=
  (angularProbability_isBrownMeasure_iff τ _ _ (Real.exp_pos _)).1
    (bishop_irrational_brown_measure θ hθ τ hv) z

end BishopOperators

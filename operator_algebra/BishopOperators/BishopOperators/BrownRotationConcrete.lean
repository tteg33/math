import BishopOperators.BrownRotationIrrational
import BishopOperators.BrownRotationHalfDisk
import BishopOperators.IrrationalFactor

/-!
# The canonical irrational Bishop trace and one-disk reduction

The finite-factor theorem provides the normalized trace used by the explicit
Brown law. The last projection identity can be stated on one specified disk
centered at 2i, which contains exactly half of that measure.
-/

noncomputable section

open MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal NNReal HaagerupSchultz

namespace BishopOperators

/-- The normalized vacuum trace on the concrete irrational rotation algebra. -/
def irrationalBishopTrace (θ : ℝ) (hθ : Irrational θ) :
    TracialState (rotationAlgebra (θ : UnitAddCircle)) :=
  rotationTrace (θ : UnitAddCircle) (irrational_rotation_factor θ hθ).2.2

/-- Unconditional Brown measure of the irrational lifted Bishop operator. -/
theorem bishop_canonical_brown_measure (θ : ℝ) (hθ : Irrational θ) :
    IsBrownMeasure (irrationalBishopTrace θ hθ)
      (⟨_, phaseLift_bishop_mem (θ : UnitAddCircle)⟩ : rotationAlgebra (θ : UnitAddCircle))
      (angularProbability (Real.exp (-1))) :=
  bishop_irrational_brown_measure θ hθ _ fun _ => rfl

/-- The dimension formula on this single disk suffices, with no external
factor, Brown measure, uniqueness or rotation hypotheses. -/
theorem bishop_irrational_halfSpace_of_halfMassDisk_trace (θ : ℝ) (hθ : Irrational θ)
    (htrace : projectionTrace (irrationalBishopTrace θ hθ)
      (radialProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) (2 * Complex.I)
        (⟨Real.sqrt (2 ^ 2 + (Real.exp (-1)) ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0)) =
      angularProbability (Real.exp (-1))
        (Metric.closedBall (2 * Complex.I) (Real.sqrt (2 ^ 2 + (Real.exp (-1)) ^ 2)))) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧
      Hyperinvariant (bishop (θ : UnitAddCircle)) K :=
  bishop_halfSpace_of_single_disk (θ : UnitAddCircle) (irrational_rotation_factor θ hθ)
    (Real.exp (-1)) 2 (Real.exp_pos _) (by norm_num) (by simpa [irrationalBishopTrace] using htrace)

end BishopOperators

import BishopOperators.BishopUpperHalfPlane
import BishopOperators.BrownApplication
import BishopOperators.IntervalModel

/-! Descent of the canonical upper-half-plane projection of the classical
irrational Bishop lift to hyperinvariant half-spaces on its circle fibres and
on the independent Lebesgue half-open interval model. -/

noncomputable section

open MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal HaagerupSchultz

namespace BishopOperators

/-- The canonical upper-half-plane projection is represented by a field whose
ranges almost everywhere are hyperinvariant half-spaces for the original operator. -/
theorem bishop_upperHalfPlane_projection_fields (a : ℝ) (ha : Irrational a) :
    let P := (diskProjection (phaseLift_bishop_mem (a : UnitAddCircle)) upperHalfPlane : PhaseOperator)
    ∃ F : UnitAddCircle → ClassicalSpace →L[ℂ] ClassicalSpace,
      (∀ f : LiftedClassicalSpace, P f =ᵐ[volume] fun t => F t (f t)) ∧
      ∀ᵐ t ∂volume, IsStarProjection (F t) ∧ IsClosed ((F t).range : Set ClassicalSpace) ∧
        (¬ FiniteDimensional ℂ (F t).range) ∧ (¬ FiniteDimensional ℂ (F t).rangeᗮ) ∧
        Hyperinvariant (bishop a) (F t).range := by
  let M := rotationAlgebra (a : UnitAddCircle)
  let T := phaseLift (bishop (a : UnitAddCircle)) phaseCoordinate
  let P : M := diskProjection (phaseLift_bishop_mem (a : UnitAddCircle)) upperHalfPlane
  have htr : projectionTrace (irrationalBishopTrace a ha) P = 1/2 := bishop_upperHalfPlane_trace a ha
  have h0 : (P : PhaseOperator) ≠ 0 := by
    intro h
    have hz : P = 0 := Subtype.ext h
    rw [hz, projectionTrace_zero] at htr
    exact (show 0 < (1/2 : ℝ≥0∞) by norm_num).ne htr
  have h1 : (P : PhaseOperator) ≠ 1 := by
    intro h
    have he : P = 1 := Subtype.ext h
    rw [he, projectionTrace_one] at htr
    exact (show (1/2 : ℝ≥0∞) < 1 by norm_num).ne' htr
  have hInv : Hyperinvariant T (P : PhaseOperator).range := by
    change Hyperinvariant T (diskSubspace T upperHalfPlane).starProjection.range
    rw [Submodule.range_starProjection]
    exact diskSubspace_hyperinvariant T upperHalfPlane
  have hmodel := irrational_rotation_factor a ha
  have hcentre : Phase.ScalarCentre M := by
    intro A hA hc
    apply hmodel.1.2 A hA
    intro B hB
    exact (show Commute B A from VonNeumannAlgebra.mem_commutant_iff.mp hc B hB).symm
  exact diffuse_phase_descent classicalBasis (bishop a) phaseCoordinate M hcentre hmodel.2.1
    (phaseDiagonal_mem_commutant (a : UnitAddCircle)) P.property isStarProjection_starProjection h0 h1 hInv

/-- The field of the upper-half-plane projection gives an interval half-space
for the fractional-part Bishop operator and its full ambient commutant. -/
theorem irrational_intervalBishop_halfSpace_from_upperHalfPlane (a : ℝ) (ha : Irrational a) :
    ∃ K : Submodule ℂ IntervalSpace, IsClosed (K : Set IntervalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (intervalBishop a) K := by
  obtain ⟨F, _, hall⟩ := bishop_upperHalfPlane_projection_fields a ha
  obtain ⟨t, _, hc, hd, hd', hi⟩ := hall.exists
  exact interval_halfSpace_of_circle a ⟨(F t).range, hc, hd, hd', hi⟩

end BishopOperators

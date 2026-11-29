import BishopOperators.CanonicalApplication
import HaagerupSchultz.RadialCut

/-! A closed disk suffices for a hyperinvariant half-space at a classical angle. -/

noncomputable section

namespace BishopOperators

open MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal HaagerupSchultz

/-- The application requires only disk trace information for the nontrivial
subspace conclusion. This version takes determinant positivity as an input. -/
theorem bishop_halfSpace_of_radial_trace (α : UnitAddCircle)
    (hfactor : Phase.ScalarCentre (rotationAlgebra α))
    (hdiff : IsDiffuseVonNeumannAlgebra (rotationAlgebra α))
    (τ : TracialState (rotationAlgebra α)) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (hrot : RotationInvariant μ)
    (hdet : 0 < fugledeKadisonDeterminant τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α))
    (hdisks : HasRadialTraceOnUpperDisks (phaseLift_bishop_mem α) μ (projectionTrace τ)) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  let : IsProbabilityMeasure μ := hμ.1
  have hm := brown_upperHalfPlane_of_det τ _ μ hμ hrot hdet
  obtain ⟨P, hp, h0, h1, hi, _⟩ := exists_nontrivial_radial_projection
    (phaseLift_bishop_mem α) μ (projectionTrace τ) hm hdisks
    (projectionTrace_zero τ) (projectionTrace_one τ)
  obtain ⟨F, _, hF⟩ := diffuse_phase_descent classicalBasis (bishop α) phaseCoordinate
    (rotationAlgebra α) hfactor hdiff (phaseDiagonal_mem_commutant α) P.property hp h0 h1 hi
  obtain ⟨x, _, hc, hd, hdc, hx⟩ := hF.exists
  exact ⟨(F x).range, hc, hd, hdc, hx⟩

end BishopOperators

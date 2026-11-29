import BishopOperators.BishopUpperHalfPlaneReduction
import BishopOperators.BishopFlattenedDisk

/-! The actual power-defined upper-half-plane projection of the irrational
Bishop lift has trace one half and agrees with its fixed half-disk projection. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233
open scoped Topology NNReal ENNReal HaagerupSchultz

namespace BishopOperators

/-- The trace of the orthogonal projection onto the closed span of the radial
spaces of all disks compactly contained in the open upper half-plane. -/
theorem bishop_upperHalfPlane_trace (θ : ℝ) (hθ : Irrational θ) :
    projectionTrace (irrationalBishopTrace θ hθ)
      (diskProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) upperHalfPlane) = 1/2 :=
  bishop_upperHalfPlane_trace_of_halfProjection_limit θ hθ (bishop_halfDisk_projections_tendsto θ hθ)

/-- The upper-half-plane span is contained in the fixed half-disk radial space. -/
theorem bishop_upperHalfPlane_le_halfDisk (θ : ℝ) (hθ : Irrational θ) :
    let T := phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate
    diskSubspace T upperHalfPlane ≤ radialSubmodule (T-algebraMap ℂ _ (2*Complex.I))
      (normalHalfRadius (Real.exp (-1))) :=
  bishop_diskSubspace_upper_le_of_halfProjection_limit θ hθ (bishop_halfDisk_projections_tendsto θ hθ)

private theorem disk_radial_eq_of_nested_equalTrace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (T : M)
    (U : Set ℂ) (w : ℂ) (R : ℝ≥0) (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (hf : IsFaithfulTracialVector M Ω)
    (hle : diskSubspace (T:H →L[ℂ] H) U ≤ radialSubmodule ((T:H →L[ℂ] H)-algebraMap ℂ _ w) R)
    (he : projectionTrace τ (diskProjection T.property U) = projectionTrace τ (radialProjection T.property w R)) :
    diskProjection T.property U = radialProjection T.property w R := by
  exact starProjections_eq_of_le_of_projectionTrace_eq τ Ω hτ hf (diskProjection T.property U)
    (radialProjection T.property w R) isStarProjection_starProjection isStarProjection_starProjection
    (Submodule.starProjection_le_starProjection_iff.mpr hle) he

/-- Faithfulness promotes inclusion and equality of the two traces to equality
of their actual orthogonal projections inside the irrational rotation algebra. -/
theorem bishop_upperHalfPlane_projection_eq_halfDisk (θ : ℝ) (hθ : Irrational θ) :
    diskProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) upperHalfPlane =
      radialProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) (2*Complex.I)
        (normalHalfRadius (Real.exp (-1))) := by
  let T : rotationAlgebra (θ : UnitAddCircle) := ⟨_, phaseLift_bishop_mem _⟩
  apply disk_radial_eq_of_nested_equalTrace T upperHalfPlane (2*Complex.I) (normalHalfRadius (Real.exp (-1)))
    (irrationalBishopTrace θ hθ) phaseVacuum (fun _ => rfl) (irrational_rotation_factor θ hθ).2.2
    (bishop_upperHalfPlane_le_halfDisk θ hθ)
  rw [bishop_upperHalfPlane_trace θ hθ]
  simpa only [normalHalfRadius, show (2:ℝ)^2=4 by norm_num] using (bishop_halfMassDisk_trace θ hθ).symm

/-- The range equality stated directly for closed subspaces of the lifted space. -/
theorem bishop_upperHalfPlane_eq_halfDisk (θ : ℝ) (hθ : Irrational θ) :
    let T := phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate
    diskSubspace T upperHalfPlane = radialSubmodule (T-algebraMap ℂ _ (2*Complex.I))
      (normalHalfRadius (Real.exp (-1))) := by
  have h := congrArg (fun p : rotationAlgebra (θ : UnitAddCircle) => (p : PhaseOperator).range)
    (bishop_upperHalfPlane_projection_eq_halfDisk θ hθ)
  simpa only [diskProjection, radialProjection, Submodule.range_starProjection] using h

/-- The upper cut realizes the mass of the computed Brown measure. -/
theorem bishop_upperHalfPlane_spectralCut (θ : ℝ) (hθ : Irrational θ) :
    HasSpectralCut (rotationAlgebra (θ : UnitAddCircle))
      (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate) (angularProbability (Real.exp (-1)))
      (projectionTrace (irrationalBishopTrace θ hθ)) upperHalfPlane := by
  apply spectralCut_of_diskProjection_trace (phaseLift_bishop_mem (θ : UnitAddCircle))
  rw [bishop_upperHalfPlane_trace θ hθ, angularProbability_upperHalfPlane _ (Real.exp_pos _)]

end BishopOperators

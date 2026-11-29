import HaagerupSchultz.BrownMeasure
import HaagerupSchultz.Projection

/-! The specialization of a Haagerup–Schultz spectral cut used for phase descent. -/

open MeasureTheory
open scoped ENNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An upper-half-plane spectral cut of a rotationally invariant probability
with finite negative logarithmic moment has trace one half and a nontrivial
closed hyperinvariant range. The cut existence premise is explicit. -/
theorem halfTrace_projection_of_cut {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (τ : M → ℝ≥0∞)
    (hrot : RotationInvariant μ) (hlog : (∫⁻ z, negativeLogRadius z ∂μ) ≠ ∞)
    (hcut : HasSpectralCut M T μ τ upperHalfPlane) (hzero : τ 0 = 0) (hone : τ 1 = 1) :
    ∃ P : M, IsStarProjection (P : H →L[ℂ] H) ∧ τ P = 1 / 2 ∧
      (P : H →L[ℂ] H) ≠ 0 ∧ (P : H →L[ℂ] H) ≠ 1 ∧
      IsClosed ((P : H →L[ℂ] H).range : Set H) ∧
      (P : H →L[ℂ] H).range ≠ ⊥ ∧ (P : H →L[ℂ] H).range ≠ ⊤ ∧
      Hyperinvariant T (P : H →L[ℂ] H).range := by
  have hm := upperHalfPlane_mass_of_finiteLogMoment μ hrot hlog
  have hpos : 0 < μ upperHalfPlane := by rw [hm]; norm_num
  have hlt : μ upperHalfPlane < 1 := by rw [hm]; norm_num
  simpa only [hm] using exists_projection_of_cut hcut hzero hone hpos hlt

end HaagerupSchultz

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import HaagerupSchultz.Radial
import HaagerupSchultz.LogPotential
import OAI.Analysis.IrrationalRotation.Model.Spectral

/-! The exact scalar equality still needed for the radial construction,
using the trace and Brown measure of the same operator in the same algebra. -/

open MeasureTheory OAI.Invariant233
open scoped ENNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- A bicommutant is norm closed, so its inherited norm makes it a C*-algebra. -/
scoped instance (M : VonNeumannAlgebra H) : IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

scoped instance : SMulMemClass (VonNeumannAlgebra H) ℂ (H →L[ℂ] H) where
  smul_mem {s} c _ hx := s.toStarSubalgebra.smul_mem hx c

noncomputable scoped instance (M : VonNeumannAlgebra H) : CStarAlgebra M :=
  StarSubalgebra.cstarAlgebra M

/-- The nonnegative value of a tracial state on a projection.
The function is only used at projections. -/
noncomputable def projectionTrace (τ : TracialState M) (p : M) : ℝ≥0∞ :=
  ENNReal.ofReal (τ p).re

@[simp] theorem projectionTrace_zero (τ : TracialState M) : projectionTrace τ 0 = 0 := by
  change ENNReal.ofReal (τ.toContinuousLinearMap 0).re = 0
  simp

@[simp] theorem projectionTrace_one (τ : TracialState M) : projectionTrace τ 1 = 1 := by
  change ENNReal.ofReal (τ.toContinuousLinearMap 1).re = 1
  rw [τ.map_one]
  simp

/-- The determinant at the origin identifies the mass cut independently of
the construction of the invariant projection. -/
theorem brown_upperHalfPlane_of_det (τ : TracialState M) (T : M) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ T μ) (hrot : RotationInvariant μ)
    (hdet : 0 < fugledeKadisonDeterminant τ T) : μ upperHalfPlane = 1 / 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  have hpot : fugledeKadisonDeterminant τ T = potentialAtZero μ := by
    simpa [logarithmicPotentialDeterminant, potentialAtZero] using hμ.2.2 0
  exact upperHalfPlane_mass_of_positivePotential μ hμ.2.1 hrot (hpot ▸ hdet)

/-- For the concrete radial projection, the upper-half-plane trace formula
is the unproved analytic input. A proof of it gives a nontrivial closed
hyperinvariant range for every operator satisfying the stated Brown data. -/
theorem radial_projection_of_brown_trace (τ : TracialState M) (T : M) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ T μ) (hrot : RotationInvariant μ)
    (hdet : 0 < fugledeKadisonDeterminant τ T)
    (htrace : projectionTrace τ (diskProjection T.property upperHalfPlane) = μ upperHalfPlane) :
    ∃ P : M, IsStarProjection (P : H →L[ℂ] H) ∧ projectionTrace τ P = 1 / 2 ∧
      (P : H →L[ℂ] H) ≠ 0 ∧ (P : H →L[ℂ] H) ≠ 1 ∧
      IsClosed ((P : H →L[ℂ] H).range : Set H) ∧
      (P : H →L[ℂ] H).range ≠ ⊥ ∧ (P : H →L[ℂ] H).range ≠ ⊤ ∧
      Hyperinvariant (T : H →L[ℂ] H) (P : H →L[ℂ] H).range := by
  have hm := brown_upperHalfPlane_of_det τ T μ hμ hrot hdet
  have hpos : 0 < μ upperHalfPlane := by rw [hm]; norm_num
  have hlt : μ upperHalfPlane < 1 := by rw [hm]; norm_num
  simpa only [hm] using exists_projection_of_cut (spectralCut_of_diskProjection_trace T.property htrace)
    (projectionTrace_zero τ) (projectionTrace_one τ) hpos hlt

end HaagerupSchultz

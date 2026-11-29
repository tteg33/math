import HaagerupSchultz.Radial
import HaagerupSchultz.UpperGeometry

/-!
# A single radial cut suffices for a nontrivial projection

There is a disk of positive, strictly intermediate mass inside the open upper
half-plane as soon as that half-plane has mass one half. Its radial projection
is explicit. The required analytic identity is the closed-disk case of the
Haagerup–Schultz dimension theorem, Lemmas 7.16(iii) and 7.18 and the
translation in Corollary 7.19.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The specific disk trace formula needed for nontriviality. Only disks of
positive mass compactly contained in the upper half-plane enter the proof. -/
def HasRadialTraceOnUpperDisks {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (hT : T ∈ M) (μ : Measure ℂ) (τ : M → ℝ≥0∞) : Prop :=
  ∀ (z : ℂ) (r : ℝ≥0), 0 < r → Metric.closedBall z (r : ℝ) ⊆ upperHalfPlane →
    0 < μ (Metric.closedBall z (r : ℝ)) →
    τ (radialProjection hT z r) = μ (Metric.closedBall z (r : ℝ))

/-- A nontrivial hyperinvariant projection from the published radial disk
trace formula. The witness records the disk and identifies the actual operator. -/
theorem exists_nontrivial_radial_projection {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (hT : T ∈ M) (μ : Measure ℂ) [IsProbabilityMeasure μ] (τ : M → ℝ≥0∞)
    (hmass : μ upperHalfPlane = 1 / 2) (hdisk : HasRadialTraceOnUpperDisks hT μ τ)
    (hzero : τ 0 = 0) (hone : τ 1 = 1) :
    ∃ P : M, IsStarProjection (P : H →L[ℂ] H) ∧ (P : H →L[ℂ] H) ≠ 0 ∧
      (P : H →L[ℂ] H) ≠ 1 ∧ Hyperinvariant T (P : H →L[ℂ] H).range ∧
      ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ Metric.closedBall z (r : ℝ) ⊆ upperHalfPlane ∧
        P = radialProjection hT z r ∧ τ P = μ (Metric.closedBall z (r : ℝ)) := by
  obtain ⟨z, r, hr, hU, hpos, hlt⟩ := exists_disk_of_half_mass μ hmass
  let P := radialProjection hT z r
  have heq : τ P = μ (Metric.closedBall z (r : ℝ)) := hdisk z r hr hU hpos
  refine ⟨P, isStarProjection_starProjection, ?_, ?_, ?_, z, r, hr, hU, rfl, heq⟩
  · intro h
    have hP : P = 0 := Subtype.ext h
    exact hpos.ne' (heq.symm.trans (hP ▸ hzero))
  · intro h
    have hP : P = 1 := Subtype.ext h
    exact hlt.ne (heq.symm.trans (hP ▸ hone))
  · change Hyperinvariant T (radialSubmodule _ r).starProjection.range
    rw [Submodule.range_starProjection]
    exact radialSubmodule_hyperinvariant T z r

end HaagerupSchultz

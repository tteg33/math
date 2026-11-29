import BishopOperators.LocalSpectrumHalfSpace
import HaagerupSchultz.DiskDimensionThreshold

/-! A strong-limit test on affine transforms of the concrete lift suffices for
a closed hyperinvariant half-space at every irrational Bishop angle. -/

noncomputable section

open MeasureTheory Filter HaagerupSchultz
open scoped Topology NNReal

namespace BishopOperators

/-- Any nontrivial radial subspace of an affine transform of the phase lift
descends to a hyperinvariant half-space for the original irrational rotation. -/
theorem irrational_bishop_halfSpace_of_affine_radial (a : ℝ) (ha : Irrational a)
    (c : ℂ) (B : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace)
    (hB : B = 1 - c • phaseLift (bishop a) phaseCoordinate) (r : ℝ≥0)
    (h0 : radialSubmodule B r ≠ ⊥) (h1 : radialSubmodule B r ≠ ⊤) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop a) K := by
  let K := radialSubmodule B r
  have hi : Hyperinvariant (phaseLift (bishop a) phaseCoordinate) K := by
    intro A hA x hx
    have hc : Commute A B := hB ▸ (Commute.one_right A).sub_right (hA.smul_right c)
    exact mapsTo_radialVectors hc r hx
  apply irrational_bishop_halfSpace_of_lifted_projection a ha K.starProjection isStarProjection_starProjection
  · intro h
    apply h0
    change K = ⊥
    rw [← Submodule.range_starProjection (U := K), h]
    exact LinearMap.range_zero
  · intro h
    apply h1
    change K = ⊤
    rw [← Submodule.range_starProjection (U := K), h]
    exact LinearMap.range_id
  · simpa only [Submodule.range_starProjection] using hi

/-- A non-scalar strong limit of normalized logarithmic powers of a single
invertible affine transform produces the irrational Bishop half-space. -/
theorem irrational_bishop_halfSpace_of_affine_log_limit (a : ℝ) (ha : Irrational a)
    (c : ℂ) (B : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace)
    (hB : B = 1 - c • phaseLift (bishop a) phaseCoordinate) (hU : IsUnit B)
    (L : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) (hL : IsSelfAdjoint L)
    (hnonscalar : ∀ t : ℝ, L ≠ algebraMap ℝ _ t)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower B n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower B n‖ ≤ C) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop a) K := by
  obtain ⟨r, _, h0, h1⟩ :=
    exists_nontrivial_radialSubmodule_of_normalizedLogPower B hU L hL hnonscalar hconv hC
  exact irrational_bishop_halfSpace_of_affine_radial a ha c B hB r h0 h1

end BishopOperators

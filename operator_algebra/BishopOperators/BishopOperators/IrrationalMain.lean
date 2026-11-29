import BishopOperators.IrrationalFactor
import BishopOperators.BrownRotationNormalized
import BishopOperators.DiskPowerNonscalar
import BishopOperators.LocalSpectrumThreshold
import HaagerupSchultz.LogPowerConvergence

/-! A closed hyperinvariant half-space for the classical irrational Bishop
operator. The only hypothesis of the main theorem is irrationality. -/

noncomputable section

open OAI.Invariant233 HaagerupSchultz Filter
open scoped HaagerupSchultz ENNReal Topology

namespace BishopOperators

/-- Every irrational classical Bishop operator on complex circle L² has a
closed hyperinvariant subspace of infinite dimension and infinite codimension. -/
theorem irrational_bishop_hyperinvariant_halfSpace (a : ℝ) (ha : Irrational a) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop a) K := by
  let α : UnitAddCircle := a
  let M := rotationAlgebra α
  let hfactor := irrational_rotation_factor a ha
  let τ := rotationTrace α hfactor.2.2
  let B := normalizedBishop α
  let b : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace := B
  let : Nontrivial LiftedClassicalSpace := hfactor.1.1
  have hB : IsUnit B := normalizedBishop_isUnit α
  have hu : IsUnit b := hB.map M.toStarSubalgebra.subtype
  have hτ (X : M) : τ X = inner ℂ phaseVacuum ((X : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) phaseVacuum) := rfl
  obtain ⟨L, _, hL, hconv, C, hC⟩ := normalizedLogPower_strong_convergence B.property hu phaseVacuum hfactor.2.2 τ hτ
  have hnon := normalizedLogPower_limit_nonscalar τ phaseVacuum hfactor.2.2.1 hτ B hB
    (normalizedBishop_pow_determinant a ha τ (fun _ => rfl))
    (mul_pos (bishopScale_pos α) (Real.exp_pos (-1)))
    (fun z => (normalizedBishop_shifted_determinant a ha τ (fun _ => rfl) z).ge)
    L (hconv phaseVacuum)
  exact irrational_bishop_halfSpace_of_affine_log_limit a ha (bishopScale α : ℂ)
    b rfl hu L hL hnon hconv hC

/-- The nonzero proper subspace formulation, with the ambient commutant
written out. Here `A` ranges over every bounded complex-linear operator. -/
theorem irrational_bishop_hyperinvariant (a : ℝ) (ha : Irrational a) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ A : ClassicalSpace →L[ℂ] ClassicalSpace, Commute A (bishop a) → ∀ x ∈ K, A x ∈ K := by
  obtain ⟨K, hclosed, hdim, hcodim, hinv⟩ := irrational_bishop_hyperinvariant_halfSpace a ha
  refine ⟨K, hclosed, ?_, ?_, hinv⟩
  · rintro rfl
    exact hdim inferInstance
  · rintro rfl
    rw [Submodule.top_orthogonal_eq_bot] at hcodim
    exact hcodim inferInstance

end BishopOperators

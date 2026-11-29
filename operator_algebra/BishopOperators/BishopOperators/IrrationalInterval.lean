import BishopOperators.IntervalModel
import BishopOperators.IrrationalMain

/-! The irrational Bishop theorem on ordinary complex L² of the half-open interval. -/

open HaagerupSchultz

namespace BishopOperators

/-- Every irrational fractional-part Bishop operator on L²[0,1) has a closed
hyperinvariant half-space. Its action almost everywhere is given by
`intervalBishop_apply_ae`. -/
theorem irrational_intervalBishop_hyperinvariant_halfSpace (a : ℝ) (ha : Irrational a) :
    ∃ K : Submodule ℂ IntervalSpace, IsClosed (K : Set IntervalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (intervalBishop a) K :=
  interval_halfSpace_of_circle a (irrational_bishop_hyperinvariant_halfSpace a ha)

/-- The same conclusion stated as a nonzero proper closed subspace, with
invariance quantified over every commuting bounded complex-linear operator. -/
theorem irrational_intervalBishop_hyperinvariant (a : ℝ) (ha : Irrational a) :
    ∃ K : Submodule ℂ IntervalSpace, IsClosed (K : Set IntervalSpace) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ A : IntervalSpace →L[ℂ] IntervalSpace, Commute A (intervalBishop a) → ∀ x ∈ K, A x ∈ K := by
  obtain ⟨K, hc, hd, hd', hi⟩ := irrational_intervalBishop_hyperinvariant_halfSpace a ha
  refine ⟨K, hc, ?_, ?_, hi⟩
  · rintro rfl
    exact hd inferInstance
  · rintro rfl
    rw [Submodule.top_orthogonal_eq_bot] at hd'
    exact hd' inferInstance

end BishopOperators

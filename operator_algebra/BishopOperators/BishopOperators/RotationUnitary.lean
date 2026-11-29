import BishopOperators.RotationAlgebra

/-! The unweighted lifted rotation is unitary in its generated algebra. -/

open MeasureTheory OAI.Invariant233 L2Multiplication
open scoped ENNReal

namespace BishopOperators

private theorem rotate_cancel (α : UnitAddCircle) (f : ClassicalSpace) :
    rotate α (rotate (-α) f) = f := by
  apply Lp.ext
  have hp := measurePreserving_add_right (volume : Measure UnitAddCircle) α
  filter_upwards [Lp.coeFn_compMeasurePreserving (rotate (-α) f) hp,
    hp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (-α)))]
    with θ h₁ h₂
  change rotate α (rotate (-α) f) θ = (rotate (-α) f) (θ + α) at h₁
  change rotate (-α) f (θ + α) = f (θ + α + -α) at h₂
  simpa only [add_neg_cancel_right] using h₁.trans h₂

private theorem phaseLift_inv (α : UnitAddCircle)
    (z w : Lp ℂ ∞ (volume : Measure UnitAddCircle))
    (hzw : ∀ᵐ θ ∂volume, z θ * w θ = 1) :
    phaseLift (rotate α) z * phaseLift (rotate (-α)) w = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [phaseLift_coe (rotate α) z (phaseLift (rotate (-α)) w f),
    phaseLift_coe (rotate (-α)) w f, hzw] with θ h h' hzw'
  change phaseLift (rotate α) z (phaseLift (rotate (-α)) w f) θ = f θ
  rw [h, h', map_smul, smul_smul, hzw', one_smul, rotate_cancel]

/-- The lifted unweighted rotation is unitary on the ambient Hilbert space. -/
theorem phaseLift_rotate_unitary_ambient (α : UnitAddCircle) :
    phaseLift (rotate α) phaseCoordinate ∈ unitary (LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) := by
  have hphase : phaseCoordinate =ᵐ[volume] fun θ => (AddCircle.toCircle θ : ℂ) := MemLp.coeFn_toLp _
  have hzw : ∀ᵐ θ ∂volume, phaseCoordinate θ * (star phaseCoordinate) θ = 1 := by
    filter_upwards [hphase, Lp.coeFn_star phaseCoordinate] with θ h hz
    rw [hz, Pi.star_apply, h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Circle.norm_coe]
    norm_num
  have huw : IsUnit (phaseLift (rotate α) phaseCoordinate) := by
    refine isUnit_iff_exists.mpr ⟨phaseLift (rotate (-α)) (star phaseCoordinate),
      phaseLift_inv α _ _ hzw, ?_⟩
    simpa only [neg_neg] using phaseLift_inv (-α) (star phaseCoordinate) phaseCoordinate
      (hzw.mono fun θ h => (mul_comm _ _).trans h)
  apply huw.mem_unitary_of_star_mul_self
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
  intro f
  have heq : ∀ᵐ θ ∂volume, ‖phaseLift (rotate α) phaseCoordinate f θ‖ = ‖f θ‖ := by
    filter_upwards [phaseLift_coe (rotate α) phaseCoordinate f, hphase] with θ hl hz
    rw [hl, norm_smul, hz, Circle.norm_coe, one_mul]
    exact Lp.norm_compMeasurePreserving _ _
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.ge))

private theorem unitary_in_subalgebra {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (M : VonNeumannAlgebra E)
    (A : E →L[ℂ] E) (h : A ∈ M) (hu : A ∈ unitary (E →L[ℂ] E)) :
    (⟨A, h⟩ : M) ∈ unitary M := by
  apply Unitary.mem_iff.mpr
  exact ⟨Subtype.ext (Unitary.star_mul_self_of_mem hu),
    Subtype.ext (Unitary.mul_star_self_of_mem hu)⟩

/-- The same unitary, as an element of the rotation algebra. -/
theorem phaseLift_rotate_unitary (α : UnitAddCircle) :
    (⟨phaseLift (rotate α) phaseCoordinate, phaseLift_rotate_mem α⟩ : rotationAlgebra α) ∈
      unitary (rotationAlgebra α) :=
  unitary_in_subalgebra (rotationAlgebra α) _ (phaseLift_rotate_mem α) (phaseLift_rotate_unitary_ambient α)

end BishopOperators

import BishopOperators.RotationAlgebra

/-! Phase translations are gauge unitaries normalizing the rotation algebra. -/

open MeasureTheory Set OAI.Invariant233 L2Multiplication
open scoped ENNReal

namespace BishopOperators

noncomputable section

/-- Translation of the phase variable is a surjective isometry of vector-valued L². -/
def phaseTranslation (β : UnitAddCircle) :
    LiftedClassicalSpace ≃ₗᵢ[ℂ] LiftedClassicalSpace := by
  let U (γ : UnitAddCircle) : LiftedClassicalSpace →ₗᵢ[ℂ] LiftedClassicalSpace :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun θ => θ + γ) (measurePreserving_add_right volume γ)
  refine LinearIsometryEquiv.ofSurjective (U β) ?_
  intro f
  refine ⟨U (-β) f, Lp.ext ?_⟩
  have hp := measurePreserving_add_right (volume : Measure UnitAddCircle) β
  filter_upwards [Lp.coeFn_compMeasurePreserving (U (-β) f) hp,
    hp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (-β)))]
    with θ h₁ h₂
  change U β (U (-β) f) θ = (U (-β) f) (θ + β) at h₁
  change U (-β) f (θ + β) = f (θ + β + -β) at h₂
  simpa only [add_neg_cancel_right] using h₁.trans h₂

theorem phaseTranslation_coe (β : UnitAddCircle) (f : LiftedClassicalSpace) :
    phaseTranslation β f =ᵐ[volume] fun θ => f (θ + β) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume β)

attribute [local irreducible] phaseTranslation

private theorem phaseCoordinate_ae :
    phaseCoordinate =ᵐ[volume] fun θ => (AddCircle.toCircle θ : ℂ) :=
  MemLp.coeFn_toLp _

/-- Translating the phase conjugates the lifted operator to its scalar rotation. -/
theorem phaseTranslation_conj_phaseLift (β : UnitAddCircle)
    (T : ClassicalSpace →L[ℂ] ClassicalSpace) :
    (phaseTranslation β).conjStarAlgEquiv (phaseLift T phaseCoordinate) =
      (AddCircle.toCircle β : ℂ) • phaseLift T phaseCoordinate := by
  apply ContinuousLinearMap.ext
  intro u
  let f := (phaseTranslation β).symm u
  have hfu : u = phaseTranslation β f := ((phaseTranslation β).apply_symm_apply u).symm
  rw [hfu]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, smul_apply]
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure UnitAddCircle) β).quasiMeasurePreserving
  filter_upwards [phaseTranslation_coe β (phaseLift T phaseCoordinate f),
    hp.ae_eq_comp (phaseLift_coe T phaseCoordinate f), hp.ae_eq_comp phaseCoordinate_ae,
    phaseLift_coe T phaseCoordinate (phaseTranslation β f), phaseTranslation_coe β f,
    phaseCoordinate_ae, Lp.coeFn_smul (AddCircle.toCircle β : ℂ)
      (phaseLift T phaseCoordinate (phaseTranslation β f))] with θ hu h₁ h₂ h₃ h₄ hz hs
  change phaseLift T phaseCoordinate f (θ + β) = _ at h₁
  change phaseCoordinate (θ + β) = _ at h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [hu, h₁, h₂, AddCircle.toCircle_add, Circle.coe_mul, hs, Pi.smul_apply, h₃, h₄, hz,
    smul_smul, mul_comm]

/-- Phase translation fixes every base multiplication operator. -/
theorem phaseTranslation_conj_baseMultiplier (β : UnitAddCircle)
    (g : Lp ℂ ∞ (volume : Measure UnitAddCircle)) :
    (phaseTranslation β).conjStarAlgEquiv (baseMultiplierLift g) = baseMultiplierLift g := by
  apply ContinuousLinearMap.ext
  intro u
  let f := (phaseTranslation β).symm u
  have hfu : u = phaseTranslation β f := ((phaseTranslation β).apply_symm_apply u).symm
  rw [hfu]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  let B := multiplier (E := ℂ) g
  have hp := (measurePreserving_add_right (volume : Measure UnitAddCircle) β).quasiMeasurePreserving
  filter_upwards [phaseTranslation_coe β (baseMultiplierLift g f),
    hp.ae_eq_comp (B.coeFn_compLpL f), B.coeFn_compLpL (phaseTranslation β f),
    phaseTranslation_coe β f] with θ ht hB hB' hf
  change baseMultiplierLift g f (θ + β) = B (f (θ + β)) at hB
  change baseMultiplierLift g (phaseTranslation β f) θ = B (phaseTranslation β f θ) at hB'
  rw [ht, hB, hB', hf]

private theorem map_mem_generated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : (E →L[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E)) {S : Set (E →L[ℂ] E)}
    {M : VonNeumannAlgebra E} (hgen : ∀ A ∈ S, e A ∈ M)
    {A : E →L[ℂ] E} (hA : A ∈ vonNeumannGenerated S) : e A ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  have hback : e.symm B ∈ (vonNeumannGenerated S).commutant := by
    apply (mem_commutant_vonNeumannGenerated_iff _ _).mpr
    intro C hC
    have hc := hgen C hC
    constructor
    · apply e.injective
      change e (C * e.symm B) = e (e.symm B * C)
      simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using
        VonNeumannAlgebra.mem_commutant_iff.mp hB _ hc
    · apply e.injective
      change e (star C * e.symm B) = e (e.symm B * star C)
      simpa only [map_mul, map_star, StarAlgEquiv.apply_symm_apply] using
        VonNeumannAlgebra.mem_commutant_iff.mp hB _ (star_mem hc)
  have hall := (VonNeumannAlgebra.mem_commutant_iff.mp hback A hA).symm
  simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using congrArg e hall

private theorem inverse_scales {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : (E →L[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E)) {c : ℂ} (hc : c ≠ 0)
    {A : E →L[ℂ] E} (h : e A = c • A) : e.symm A = c⁻¹ • A := by
  have h' : e (c⁻¹ • A) = A := by
    rw [map_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact (congrArg e.symm h').symm.trans (by simp)

private theorem normalizes_of_scales_generators {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (e : (E →L[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E))
    (S : Set (E →L[ℂ] E)) (hs : ∀ B ∈ S, ∃ c : ℂ, c ≠ 0 ∧ e B = c • B)
    (A : E →L[ℂ] E) : e A ∈ vonNeumannGenerated S ↔ A ∈ vonNeumannGenerated S := by
  have hfor (B : E →L[ℂ] E) (hB : B ∈ S) : e B ∈ vonNeumannGenerated S := by
    obtain ⟨c, _, hc⟩ := hs B hB
    rw [hc]
    exact (vonNeumannGenerated S).toStarSubalgebra.smul_mem (subset_vonNeumannGenerated S hB) c
  have hback (B : E →L[ℂ] E) (hB : B ∈ S) : e.symm B ∈ vonNeumannGenerated S := by
    obtain ⟨c, hne, hc⟩ := hs B hB
    rw [inverse_scales e hne hc]
    exact (vonNeumannGenerated S).toStarSubalgebra.smul_mem (subset_vonNeumannGenerated S hB) c⁻¹
  refine ⟨fun h => ?_, map_mem_generated e hfor⟩
  simpa only [StarAlgEquiv.symm_apply_apply] using map_mem_generated e.symm hback h

/-- The gauge unitaries normalize the concrete rotation algebra. -/
theorem phaseTranslation_normalizes (α β : UnitAddCircle)
    (A : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) :
    (phaseTranslation β).conjStarAlgEquiv A ∈ rotationAlgebra α ↔ A ∈ rotationAlgebra α := by
  apply normalizes_of_scales_generators (phaseTranslation β).conjStarAlgEquiv (rotationGenerators α)
  intro B hB
  rcases hB with hB | ⟨g, hB⟩
  · subst B
    exact ⟨_, Circle.coe_ne_zero _, phaseTranslation_conj_phaseLift β _⟩
  · subst B
    exact ⟨1, one_ne_zero, (phaseTranslation_conj_baseMultiplier β g).trans (one_smul ℂ _).symm⟩

set_option maxHeartbeats 1000000 in
/-- Every rotation of the lifted operator is realized by a unitary normalizing
the same concrete algebra. The theorem does not presuppose a Brown measure. -/
theorem phaseLift_unitary_rotation (α : UnitAddCircle) (T : ClassicalSpace →L[ℂ] ClassicalSpace)
    (c : ℂ) (hc : ‖c‖ = 1) :
    ∃ U : LiftedClassicalSpace ≃ₗᵢ[ℂ] LiftedClassicalSpace,
      U.conjStarAlgEquiv (phaseLift T phaseCoordinate) = c • phaseLift T phaseCoordinate ∧
      ∀ A, U.conjStarAlgEquiv A ∈ rotationAlgebra α ↔ A ∈ rotationAlgebra α := by
  let z : Circle := ⟨c, (mem_sphere_zero_iff_norm.mpr hc)⟩
  obtain ⟨β, hβ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  rw [AddCircle.homeomorphCircle_apply] at hβ
  have hβc : (AddCircle.toCircle β : ℂ) = c := congrArg (fun v : Circle => (v : ℂ)) hβ
  have heq := phaseTranslation_conj_phaseLift β T
  rw [hβc] at heq
  exact ⟨phaseTranslation β, heq, phaseTranslation_normalizes α β⟩

end

end BishopOperators

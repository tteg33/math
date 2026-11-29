import BishopOperators.CoefficientAlgebra
import BishopOperators.Gauge
import BishopOperators.GaugeBrown

/-! The phase action preserves the vacuum state on the concrete rotation algebra. -/

open MeasureTheory OAI.Invariant233
open scoped HaagerupSchultz ENNReal

namespace BishopOperators

noncomputable section

/-- The vector used for the canonical trace is constant in the phase coordinate. -/
theorem phaseTranslation_vacuum (β : UnitAddCircle) : phaseTranslation β phaseVacuum = phaseVacuum := by
  let v : ClassicalSpace := Lp.const 2 (volume : Measure UnitAddCircle) (1 : ℂ)
  have hv : phaseVacuum =ᵐ[volume] fun _ => v := Lp.coeFn_const 2 volume v
  have ht := (measurePreserving_add_right (volume : Measure UnitAddCircle) β).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [phaseTranslation_coe β phaseVacuum, ht.ae_eq_comp hv, hv] with θ hr hs hvθ
  change phaseVacuum (θ + β) = v at hs
  exact hr.trans (hs.trans hvθ.symm)

private theorem vectorTrace_fixed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E)
    {v : E} (h : U v = v) (A : E →L[ℂ] E) :
    vectorTrace v (U.conjStarAlgEquiv A) = vectorTrace v A := by
  have hinv : U.symm v = v := (congrArg U.symm h).symm.trans (U.symm_apply_apply v)
  change inner ℂ v (U (A (U.symm v))) = inner ℂ v (A v)
  rw [hinv]
  exact (congrArg (fun w : E => inner ℂ w (U (A v))) h).symm.trans (U.inner_map_map v (A v))

/-- Conjugation by the phase translation restricted to the rotation algebra. -/
def gaugeEndomorphism (α β : UnitAddCircle) : rotationAlgebra α →⋆ₐ[ℂ] rotationAlgebra α :=
  (((phaseTranslation β).conjStarAlgEquiv.toStarAlgHom).comp
    (rotationAlgebra α).toStarSubalgebra.subtype).codRestrict
    (rotationAlgebra α).toStarSubalgebra (fun A => (phaseTranslation_normalizes α β A).2 A.property)

theorem gaugeEndomorphism_trace (α β : UnitAddCircle) (τ : TracialState (rotationAlgebra α))
    (ht : ∀ A : rotationAlgebra α, τ A = vectorTrace phaseVacuum A) (A : rotationAlgebra α) :
    τ (gaugeEndomorphism α β A) = τ A := by
  exact (ht _).trans ((vectorTrace_fixed (phaseTranslation β) (phaseTranslation_vacuum β) A).trans (ht A).symm)

theorem gaugeEndomorphism_bishop (α β : UnitAddCircle) :
    let L : rotationAlgebra α := ⟨_, phaseLift_bishop_mem α⟩
    gaugeEndomorphism α β L = (AddCircle.toCircle β : ℂ) • L := by
  apply Subtype.ext
  exact phaseTranslation_conj_phaseLift β (bishop α)

/-- The canonical lift and the vacuum trace admit all scalar rotations within
the same tracial algebra. -/
theorem bishop_tracial_gauge (α : UnitAddCircle) (τ : TracialState (rotationAlgebra α))
    (ht : ∀ A : rotationAlgebra α, τ A = vectorTrace phaseVacuum A)
    (c : ℂ) (hc : ‖c‖ = 1) :
    let L : rotationAlgebra α := ⟨_, phaseLift_bishop_mem α⟩
    ∃ e : rotationAlgebra α →⋆ₐ[ℂ] rotationAlgebra α,
      (∀ A, τ (e A) = τ A) ∧ e L = c • L := by
  let z : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  let β : UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm z
  have hβ : (AddCircle.toCircle β : ℂ) = c := by
    apply congrArg (fun a : Circle => (a : ℂ)) (a₂ := z)
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z
  refine ⟨gaugeEndomorphism α β, gaugeEndomorphism_trace α β τ ht, ?_⟩
  simpa only [← hβ] using gaugeEndomorphism_bishop α β

/-- The Brown measure of the explicit lift is rotation invariant, provided its
compactly supported potential determines it and the trace is the vacuum trace. -/
theorem bishop_rotationInvariant_of_vacuum (α : UnitAddCircle)
    (τ : TracialState (rotationAlgebra α)) (μ : Measure ℂ)
    (ht : ∀ A : rotationAlgebra α, τ A = vectorTrace phaseVacuum A)
    (hμ : IsBrownMeasure τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (huniq : HaagerupSchultz.DeterminedByPotential μ) : HaagerupSchultz.RotationInvariant μ :=
  rotationInvariant_of_tracial_gauge τ _ μ hμ huniq (bishop_tracial_gauge α τ ht)

end

end BishopOperators

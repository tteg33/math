import BishopOperators.CoefficientAlgebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A single base character generates the continuous base multipliers in the phase representation. -/

open MeasureTheory Set Filter OAI.Invariant233 L2Multiplication
open scoped ENNReal Topology HaagerupSchultz CStarAlgebra

namespace BishopOperators
noncomputable section

abbrev PhaseOperator := LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace

private def circleQuotient : C(unitInterval, UnitAddCircle) :=
  ⟨fun x => (x.val : UnitAddCircle), continuous_quotient_mk'.comp continuous_subtype_val⟩

/-- The continuous base symbols represented on the full phase Hilbert space. -/
def continuousBaseHom : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] PhaseOperator :=
  ((rotationAlgebra 0).toStarSubalgebra.subtype).comp
    ((intervalRepresentation 0).comp (circleQuotient.compStarAlgHom' ℂ ℂ))

/-- The continuous-symbol representation agrees with the Haar-space multiplier. -/
theorem continuousBaseHom_apply (f : C(UnitAddCircle, ℂ)) :
    continuousBaseHom f = baseMultiplierLift (ContinuousMap.toLp ∞ volume ℂ f) := by
  change baseMultiplierLift (intervalSymbol (f.comp circleQuotient)) = _
  congr 1
  apply Lp.ext
  have hs : intervalSymbol (f.comp circleQuotient) =ᵐ[volume]
      fun x => f (circleQuotient (intervalValue x)) := MemLp.coeFn_toLp _
  filter_upwards [hs, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) volume f] with x hx hy
  change (intervalSymbol (f.comp circleQuotient)) x = _ at hx
  rw [hx, hy]
  change f (((AddCircle.equivIco 1 0 x).val : ℝ) : UnitAddCircle) = f x
  rw [AddCircle.coe_equivIco]

/-- The character separates points of the circle, so continuous multipliers
belong to every von Neumann algebra containing the base character multiplier. -/
theorem continuousBaseHom_mem_of_character (M : VonNeumannAlgebra LiftedClassicalSpace)
    (h : baseMultiplierLift phaseCoordinate ∈ M) (f : C(UnitAddCircle, ℂ)) :
    continuousBaseHom f ∈ M := by
  let S := M.toStarSubalgebra.comap continuousBaseHom
  let χ : C(UnitAddCircle, ℂ) := ⟨fun x => (AddCircle.toCircle x : ℂ),
    continuous_subtype_val.comp AddCircle.continuous_toCircle⟩
  have hχs : (ContinuousMap.toLp ∞ volume ℂ χ) = phaseCoordinate := by
    apply Lp.ext
    have hphase : phaseCoordinate =ᵐ[volume] fun x : UnitAddCircle => (AddCircle.toCircle x : ℂ) :=
      MemLp.coeFn_toLp _
    exact (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) volume χ).trans hphase.symm
  have hχ : χ ∈ S := by
    change continuousBaseHom χ ∈ M
    rw [continuousBaseHom_apply, hχs]
    exact h
  have sep : S.SeparatesPoints := by
    intro x y hxy
    refine ⟨χ, ⟨χ, hχ, rfl⟩, ?_⟩
    exact fun e => hxy (AddCircle.injective_toCircle one_ne_zero (Subtype.ext e))
  have hclosed : IsClosed (S : Set C(UnitAddCircle, ℂ)) :=
    (show IsClosed (M : Set PhaseOperator) by infer_instance).preimage (map_continuous continuousBaseHom)
  have hle : S.topologicalClosure ≤ S := StarSubalgebra.topologicalClosure_minimal le_rfl hclosed
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S sep] at hle
  exact hle (show f ∈ (⊤ : StarSubalgebra ℂ C(UnitAddCircle, ℂ)) from trivial)

end
end BishopOperators

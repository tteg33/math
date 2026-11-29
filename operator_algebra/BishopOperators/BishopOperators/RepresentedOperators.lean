import BishopOperators.PhaseDescent
import OAI.Analysis.IrrationalRotation.Analysis.RepresentedFieldInvariance

/-!
# Phase lifts on vector-valued L²

The phase lift acts by `z θ • T` on the fibre at `θ`. Every member of the
commutant of `T` acts on the lifted space as a constant field. Decomposing
a projection that commutes with all scalar multipliers then gives a measurable
field of projections with hyperinvariant range on a single conull set.
-/

open MeasureTheory TopologicalSpace
open OAI.Invariant233 L2Multiplication
open scoped ENNReal

namespace BishopOperators

noncomputable section

variable {Θ H : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The phase lift of a bounded operator. -/
def phaseLift (T : H →L[ℂ] H) (z : Lp ℂ ∞ μ) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  multiplier z * T.compLpL 2 μ

theorem phaseLift_coe (T : H →L[ℂ] H) (z : Lp ℂ ∞ μ) (f : Lp H 2 μ) :
    phaseLift T z f =ᵐ[μ] fun θ => z θ • T (f θ) := by
  filter_upwards [multiplier_coe z (T.compLpL 2 μ f), T.coeFn_compLpL f]
    with θ hm ht
  change multiplier z (T.compLpL 2 μ f) θ = _
  rw [hm, ht]

/-- Constant lifts of commuting operators commute with the full phase lift. -/
theorem commute_phaseLift (T A : H →L[ℂ] H) (z : Lp ℂ ∞ μ) (hA : Commute A T) :
    Commute (A.compLpL 2 μ) (phaseLift T z) := by
  show A.compLpL 2 μ * phaseLift T z = phaseLift T z * A.compLpL 2 μ
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (phaseLift T z f), phaseLift_coe T z f,
    phaseLift_coe T z (A.compLpL 2 μ f), A.coeFn_compLpL f] with θ ha ht ht' ha'
  change (A.compLpL 2 μ) (phaseLift T z f) θ = phaseLift T z (A.compLpL 2 μ f) θ
  rw [ha, ht, ht', ha', map_smul]
  exact congrArg (fun v : H => z θ • v) (DFunLike.congr_fun hA.eq (f θ))

variable [CompleteSpace H] [IsFiniteMeasure μ]

/-- Descent for an ambient hyperinvariant projection commuting with every
scalar multiplier. The phase can be any essentially bounded scalar field. -/
theorem phase_field_descent {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H) (z : Lp ℂ ∞ μ) (P : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (hP : IsStarProjection P)
    (hdiag : ∀ g : Lp ℂ ∞ μ, Commute P (multiplier g))
    (hInv : HaagerupSchultz.Hyperinvariant (phaseLift T z) P.range) :
    ∃ F : Θ → H →L[ℂ] H, (∀ θ, ‖F θ‖ ≤ ‖P‖) ∧
      (∀ v : H, StronglyMeasurable fun θ => F θ v) ∧
      (∀ f : Lp H 2 μ, P f =ᵐ[μ] fun θ => F θ (f θ)) ∧
      ∀ᵐ θ ∂μ, IsStarProjection (F θ) ∧ HaagerupSchultz.Hyperinvariant T (F θ).range := by
  let := separableSpace_of_countable_hilbertBasis b
  obtain ⟨F, hnorm, hmeas, hrep, _, _, _, hproj⟩ := scalar_multiplier_fields_complete b P hdiag
  have hcorner := (HaagerupSchultz.hyperinvariant_range_iff hP.isIdempotentElem).mp hInv
  have hfixed (A : H →L[ℂ] H) (hA : Commute A T) : ∀ᵐ θ ∂μ, (1 - F θ) * A * F θ = 0 :=
    DirectIntegral.ae_invariant_of_representations b P (A.compLpL 2 μ) F (fun _ => A)
      hrep (fun f => A.coeFn_compLpL f)
      (hcorner _ (commute_phaseLift T A z hA))
  refine ⟨F, hnorm, hmeas, hrep, ?_⟩
  filter_upwards [hproj hP, ae_commutant_fibre_invariance T F hfixed] with θ hθ hc
  exact ⟨hθ, (HaagerupSchultz.hyperinvariant_range_iff hθ.isIdempotentElem).mpr hc⟩

/-- The fibrewise conclusion holds for every representative of the given projection. -/
theorem phase_field_descent_of_representation {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (z : Lp ℂ ∞ μ)
    (P : Lp H 2 μ →L[ℂ] Lp H 2 μ) (F : Θ → H →L[ℂ] H)
    (hP : IsStarProjection P)
    (hdiag : ∀ g : Lp ℂ ∞ μ, Commute P (multiplier g))
    (hInv : HaagerupSchultz.Hyperinvariant (phaseLift T z) P.range)
    (hF : ∀ f : Lp H 2 μ, P f =ᵐ[μ] fun θ => F θ (f θ)) :
    ∀ᵐ θ ∂μ, IsStarProjection (F θ) ∧ HaagerupSchultz.Hyperinvariant T (F θ).range := by
  obtain ⟨G, _, _, hG, hθ⟩ := phase_field_descent b T z P hP hdiag hInv
  filter_upwards [field_unique_of_representation b P F G hF hG, hθ] with θ heq h
  simpa only [heq] using h

end

end BishopOperators

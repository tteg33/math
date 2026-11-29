import BishopOperators.Main
import BishopOperators.HalfSpace
import BishopOperators.LogWeight
import HaagerupSchultz.SpectralTrace

/-! The half-space conclusion for a diffuse lifted factor, and the application
to the classical weight with the remaining analytic equalities written out. -/

noncomputable section

namespace BishopOperators

open MeasureTheory TopologicalSpace HaagerupSchultz OAI.Invariant233 L2Multiplication
open scoped ENNReal HaagerupSchultz

variable {X E : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Phase descent in a diffuse factor gives infinite rank and infinite corank
at the same phases, as well as hyperinvariance under the ambient commutant. -/
theorem diffuse_phase_descent {ι : Type*} [Countable ι] [Nontrivial E] [IsFiniteMeasure ν]
    (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (z : Lp ℂ ∞ ν)
    (M : VonNeumannAlgebra (Lp E 2 ν)) (hM : Phase.ScalarCentre M)
    (hdiff : IsDiffuseVonNeumannAlgebra M) (hD : DiagonalInCommutant M)
    {P : Lp E 2 ν →L[ℂ] Lp E 2 ν} (hPM : P ∈ M) (hP : IsStarProjection P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) (hInv : Hyperinvariant (phaseLift T z) P.range) :
    ∃ F : X → E →L[ℂ] E, (∀ f : Lp E 2 ν, P f =ᵐ[ν] fun x => F x (f x)) ∧
      ∀ᵐ x ∂ν, IsStarProjection (F x) ∧ IsClosed ((F x).range : Set E) ∧
        (¬ FiniteDimensional ℂ (F x).range) ∧ (¬ FiniteDimensional ℂ (F x).rangeᗮ) ∧
        Hyperinvariant T (F x).range := by
  let := separableSpace_of_countable_hilbertBasis b
  obtain ⟨F, hr, _, hF⟩ := nontrivial_phase_descent b T z M hM hD hPM hP h0 h1 hInv
  have hcut : Phase.HasDiagonalCutoffs M := fun s hs =>
    ⟨_, hD (indicatorConstLp ∞ hs (measure_ne_top ν s) (1 : ℂ)), multiplier_indicator_coe s hs⟩
  have hFields : Phase.HasMeasurableFields M := by
    intro A hA
    obtain ⟨G, _, hm, hg⟩ := exists_field_of_commutes b A
      (fun g => VonNeumannAlgebra.mem_commutant_iff.mp (hD g) A hA)
    exact ⟨G, hm, hg⟩
  have hdim := Phase.ae_half_space_of_diffuse M hM hcut hFields hdiff hPM hP h0 h1
    (F := F) hr (hF.mono fun _ h => h.1)
  refine ⟨F, hr, ?_⟩
  filter_upwards [hF, hdim] with x hx hd
  exact ⟨hx.1, hx.2.1, hd.1, hd.2, hx.2.2.2.2⟩

abbrev LiftedSpace := Lp ClassicalSpace 2 (volume : Measure UnitAddCircle)

/-- The exact conditional theorem for the classical operator. The regularized
trace assumption relates the operator in the lifted algebra to the interval
weight. The last equality concerns a specified projection constructed from
powers of that same lift. -/
theorem bishop_halfSpace_of_brown_trace (α : UnitAddCircle)
    (M : VonNeumannAlgebra LiftedSpace) (hM : Phase.ScalarCentre M)
    (hdiff : IsDiffuseVonNeumannAlgebra M) (hD : DiagonalInCommutant M)
    (hL : phaseLift (bishop α) phaseCoordinate ∈ M)
    (τ : TracialState M) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ (⟨_, hL⟩ : M) μ) (hrot : RotationInvariant μ)
    (hweight : ∀ ε : {r : ℝ // 0 < r},
      (τ (CFC.log (star (⟨_, hL⟩ : M) * (⟨_, hL⟩ : M) + ε.val • (1 : M)))).re =
        ∫ θ : UnitAddCircle, Real.log (‖weight θ‖ ^ 2 + ε.val))
    (htrace : projectionTrace τ (diskProjection hL upperHalfPlane) = μ upperHalfPlane) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  let L : M := ⟨_, hL⟩
  have hdet : 0 < fugledeKadisonDeterminant τ L := by
    unfold fugledeKadisonDeterminant
    simpa only [L, hweight] using regularized_weight_pos
  obtain ⟨P, hp, _, hp0, hp1, _, _, _, hinv⟩ :=
    radial_projection_of_brown_trace τ L μ hμ hrot hdet htrace
  obtain ⟨F, _, hF⟩ := diffuse_phase_descent classicalBasis (bishop α) phaseCoordinate M hM
    hdiff hD P.property hp hp0 hp1 hinv
  obtain ⟨x, _, hc, hd, hdc, hi⟩ := hF.exists
  exact ⟨(F x).range, hc, hd, hdc, hi⟩

end BishopOperators

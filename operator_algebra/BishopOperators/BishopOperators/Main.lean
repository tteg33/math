import BishopOperators.Classical
import BishopOperators.RepresentedOperators
import BishopOperators.FactorSupport
import HaagerupSchultz.UpperHalfPlane
import Mathlib.Analysis.Fourier.AddCircle

/-! The passage from a nontrivial lifted projection to a proper hyperinvariant
subspace of the original operator, and its specialization to the Bishop operator. -/

noncomputable section

namespace BishopOperators

open MeasureTheory TopologicalSpace
open OAI.Invariant233 L2Multiplication
open HaagerupSchultz
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The ordinary scalar diagonal of a phase representation. -/
def DiagonalInCommutant (M : VonNeumannAlgebra (Lp E 2 ν)) : Prop :=
  ∀ g : Lp ℂ ∞ ν, (multiplier g : Lp E 2 ν →L[ℂ] Lp E 2 ν) ∈ M.commutant

omit [CompleteSpace E] in
private theorem cutoffRepresented [IsFiniteMeasure ν] (s : Set X) (hs : MeasurableSet s) :
    ∀ ξ : Lp E 2 ν, multiplier (indicatorConstLp ∞ hs (measure_ne_top ν s) (1 : ℂ)) ξ
      =ᵐ[ν] s.indicator (fun x => ξ x) := multiplier_indicator_coe s hs

/-- The nonzero/proper part of phase descent, for a general finite phase
measure and separable fibre given by a countable Hilbert basis. -/
theorem nontrivial_phase_descent {ι : Type*} [Countable ι] [Nontrivial E] [IsFiniteMeasure ν]
    (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (z : Lp ℂ ∞ ν)
    (M : VonNeumannAlgebra (Lp E 2 ν)) (hM : Phase.ScalarCentre M)
    (hD : DiagonalInCommutant M) {P : Lp E 2 ν →L[ℂ] Lp E 2 ν}
    (hPM : P ∈ M) (hP : IsStarProjection P) (h0 : P ≠ 0) (h1 : P ≠ 1)
    (hInv : Hyperinvariant (phaseLift T z) P.range) :
    ∃ F : X → E →L[ℂ] E, (∀ f : Lp E 2 ν, P f =ᵐ[ν] fun x => F x (f x)) ∧
      (∀ v : E, StronglyMeasurable fun x => F x v) ∧
      ∀ᵐ x ∂ν, IsStarProjection (F x) ∧ IsClosed ((F x).range : Set E) ∧
        (F x).range ≠ ⊥ ∧ (F x).range ≠ ⊤ ∧ Hyperinvariant T (F x).range := by
  let := separableSpace_of_countable_hilbertBasis b
  have hdiag (g : Lp ℂ ∞ ν) : Commute P (multiplier g) :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hD g) P hPM
  obtain ⟨F, _, hm, hr, hfield⟩ := phase_field_descent b T z P hP hdiag hInv
  have hcut : Phase.HasDiagonalCutoffs M := fun s hs =>
    ⟨_, hD (indicatorConstLp ∞ hs (measure_ne_top ν s) (1 : ℂ)), cutoffRepresented s hs⟩
  refine ⟨F, hr, hm, ?_⟩
  filter_upwards [hfield, Phase.ae_ne_zero_and_ne_one M hM hcut hPM h0 h1 F hm hr]
    with x hx hn
  obtain ⟨hb, ht⟩ := range_ne_bot_top hx.1.isIdempotentElem hn.1 hn.2
  exact ⟨hx.1, range_isClosed hx.1.isIdempotentElem, hb, ht, hx.2⟩

/-- A countable Fourier basis for the concrete fibre with ordinary volume. -/
def classicalBasis : HilbertBasis ℤ ℂ ClassicalSpace := by
  have eqv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  unfold ClassicalSpace
  rw [eqv]
  exact fourierBasis

instance : Nontrivial ClassicalSpace :=
  nontrivial_of_ne (classicalBasis 0) 0 (classicalBasis.orthonormal.ne_zero 0)

/-- Application to the actual interval-coordinate Bishop operator. The arguments
supply the finite-factor model and the Brown-measure information for its lift.
The conclusion quantifies over all ambient bounded operators commuting with T. -/
theorem bishop_of_spectral_cut (α : UnitAddCircle)
    (M : VonNeumannAlgebra (Lp ClassicalSpace 2 (volume : Measure UnitAddCircle)))
    (hM : Phase.ScalarCentre M) (hD : DiagonalInCommutant M)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (τ : M → ℝ≥0∞)
    (hrot : RotationInvariant μ) (hlog : (∫⁻ z, negativeLogRadius z ∂μ) ≠ ∞)
    (hcut : HasSpectralCut M (phaseLift (bishop α) phaseCoordinate) μ τ upperHalfPlane)
    (hzero : τ 0 = 0) (hone : τ 1 = 1) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      K ≠ ⊥ ∧ K ≠ ⊤ ∧ Hyperinvariant (bishop α) K := by
  obtain ⟨P, hP, _, h0, h1, _, _, _, hInv⟩ :=
    halfTrace_projection_of_cut μ τ hrot hlog hcut hzero hone
  obtain ⟨F, _, _, hF⟩ := nontrivial_phase_descent classicalBasis (bishop α) phaseCoordinate
    M hM hD P.property hP h0 h1 hInv
  obtain ⟨x, _, hc, hb, ht, hi⟩ := hF.exists
  exact ⟨(F x).range, hc, hb, ht, hi⟩

end BishopOperators

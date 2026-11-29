import BishopOperators.Upstream.RegularizedLog
import HaagerupSchultz.Gauge

/-!
# Brown-measure symmetry from a trace-preserving gauge action

A trace-preserving unital star algebra endomorphism preserves the
Fuglede–Kadison determinant, regularization by regularization. If the
endomorphisms rotate an operator by every unit phase, its scalar logarithmic
potential is radial. Uniqueness of a compactly supported measure from this
potential then gives rotational invariance of its Brown measure.
-/

open MeasureTheory OAI.Invariant233
open scoped ENNReal CStarAlgebra

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A]

/-- Trace-preserving star-algebra endomorphisms preserve the regularized determinant. -/
theorem determinant_gauge_map (τ : TracialState A) (e : A →⋆ₐ[ℂ] A)
    (he : ∀ a, τ (e a) = τ a) (a : A) :
    fugledeKadisonDeterminant τ (e a) = fugledeKadisonDeterminant τ a := by
  unfold fugledeKadisonDeterminant
  apply iInf_congr
  intro ε
  rw [← Upstream.regularizedLog_map e a ε.val ε.property, he]

/-- A unit complex phase cancels in the positive square used by the determinant. -/
theorem determinant_unitPhase (τ : TracialState A) (c : ℂ) (hc : ‖c‖ = 1) (a : A) :
    fugledeKadisonDeterminant τ (c • a) = fugledeKadisonDeterminant τ a := by
  have hscalar : star c * c = 1 := by
    simp [Complex.conj_mul', hc]
  have hsquare : star (c • a) * (c • a) = star a * a := by
    rw [star_smul, smul_mul_smul, hscalar, one_smul]
  simp only [fugledeKadisonDeterminant, hsquare]

/-- The radiality of the logarithmic potential is obtained before invoking
uniqueness of the Brown measure. -/
theorem radialPotential_of_tracial_gauge (τ : TracialState A) (T : A) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ T μ)
    (hgauge : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A,
      (∀ a, τ (e a) = τ a) ∧ e T = c • T)
    (c : ℂ) (hc : ‖c‖ = 1) (z : ℂ) :
    HaagerupSchultz.potentialAt μ (c * z) = HaagerupSchultz.potentialAt μ z := by
  obtain ⟨e, hτ, hT⟩ := hgauge c hc
  have he : e (T - algebraMap ℂ A (c * z)) = c • (T - algebraMap ℂ A z) := by
    have hz : e (algebraMap ℂ A (c * z)) = algebraMap ℂ A (c * z) := e.commutes _
    rw [map_sub, hz, hT]
    simp only [Algebra.smul_def, map_mul, mul_sub]
  calc
    HaagerupSchultz.potentialAt μ (c * z) = fugledeKadisonDeterminant τ (T - algebraMap ℂ A (c * z)) :=
      (hμ.2.2 _).symm
    _ = fugledeKadisonDeterminant τ (e (T - algebraMap ℂ A (c * z))) :=
      (determinant_gauge_map τ e hτ _).symm
    _ = fugledeKadisonDeterminant τ (T - algebraMap ℂ A z) := by
      rw [he, determinant_unitPhase τ c hc]
    _ = HaagerupSchultz.potentialAt μ z := hμ.2.2 _

/-- The only measure-uniqueness hypothesis is determination within compactly
supported probabilities, precisely the class occurring in `IsBrownMeasure`. -/
theorem rotationInvariant_of_tracial_gauge (τ : TracialState A) (T : A) (μ : Measure ℂ)
    (hμ : IsBrownMeasure τ T μ) (huniq : HaagerupSchultz.DeterminedByPotential μ)
    (hgauge : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A,
      (∀ a, τ (e a) = τ a) ∧ e T = c • T) :
    HaagerupSchultz.RotationInvariant μ := by
  let : IsProbabilityMeasure μ := hμ.1
  exact HaagerupSchultz.rotationInvariant_of_radialPotential μ hμ.2.1 huniq
    (radialPotential_of_tracial_gauge τ T μ hμ hgauge)

end BishopOperators

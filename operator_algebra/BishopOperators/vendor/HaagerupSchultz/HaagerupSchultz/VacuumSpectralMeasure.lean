import OAI.Analysis.IrrationalRotation.Model.OperatorProperties
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support

/-!
# Scalar spectral measure at a vector

The positive functional f ↦ Re⟨Ω,f(L)Ω⟩ on the compact real spectrum of a
bounded selfadjoint operator has a Riesz representing measure. Its pushforward
to ℝ is a probability precisely when the vector has norm one.
-/

noncomputable section

open Set MeasureTheory OAI.Invariant233 CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal Topology

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive real functional in the Riesz representation theorem for the
vector Ω and the selfadjoint operator L. -/
def vacuumSpectralFunctional (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    C_c(spectrum ℝ L, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (vectorTrace Ω (cfcHom hL f.toContinuousMap)).re
  map_add' f g := by
    change (inner ℂ Ω (cfcHom hL (f.toContinuousMap + g.toContinuousMap) Ω)).re = _
    rw [map_add]
    simp [vectorTrace, inner_add_right]
  map_smul' r f := by
    change (inner ℂ Ω (cfcHom hL (r • f.toContinuousMap) Ω)).re = _
    rw [map_smul, _root_.smul_apply, ← IsScalarTower.algebraMap_smul ℂ r,
      inner_smul_right]
    simp [vectorTrace]
  monotone' f g h := by
    have he : cfcHom hL f.toContinuousMap ≤ cfcHom hL g.toContinuousMap :=
      (cfcHom_le_iff hL).mpr h
    have hp := (ContinuousLinearMap.le_def.mp he).re_inner_nonneg_right Ω
    change 0 ≤ (inner ℂ Ω ((cfcHom hL g.toContinuousMap - cfcHom hL f.toContinuousMap) Ω)).re at hp
    simpa only [vectorTrace, _root_.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hp

/-- The representing measure on the real spectrum, pushed forward along
the inclusion of the spectrum in the real line. -/
def vacuumSpectralMeasure (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) : Measure ℝ :=
  (RealRMK.rieszMeasure (vacuumSpectralFunctional Ω L hL)).map Subtype.val

instance vacuumSpectralMeasure_finite (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    IsFiniteMeasure (vacuumSpectralMeasure Ω L hL) := by
  unfold vacuumSpectralMeasure
  infer_instance

/-- The continuous functional-calculus integral characterizing the law. -/
theorem integral_vacuumSpectralMeasure (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂vacuumSpectralMeasure Ω L hL = (vectorTrace Ω (cfc f L)).re := by
  let g : C_c(spectrum ℝ L, ℝ) :=
    ⟨⟨fun t => f t, hf.comp continuous_subtype_val⟩, HasCompactSupport.of_compactSpace _⟩
  rw [vacuumSpectralMeasure, integral_map (by fun_prop) hf.aestronglyMeasurable]
  change ∫ t, g t ∂(RealRMK.rieszMeasure (vacuumSpectralFunctional Ω L hL)) = _
  rw [RealRMK.integral_rieszMeasure]
  change (vectorTrace Ω (cfcHom hL g.toContinuousMap)).re = _
  rw [cfc_apply f L hL hf.continuousOn]
  rfl

/-- The second moment of the spectral law is the squared norm of the
operator applied to the representing vector. -/
theorem integral_sq_vacuumSpectralMeasure (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    ∫ x, x ^ 2 ∂vacuumSpectralMeasure Ω L hL = ‖L Ω‖ ^ 2 := by
  rw [integral_vacuumSpectralMeasure Ω L hL _ (by fun_prop), cfc_pow_id _ _ hL, pow_two]
  have he : L * L = star L * L := by rw [hL.star_eq]
  rw [he]
  change (inner ℂ Ω (L.adjoint (L Ω))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The scalar spectral law of a unit vector is a probability. -/
theorem vacuumSpectralMeasure_probability (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (hΩ : ‖Ω‖ = 1) : IsProbabilityMeasure (vacuumSpectralMeasure Ω L hL) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have h := integral_vacuumSpectralMeasure Ω L hL (fun _ => (1 : ℝ)) continuous_const
  simpa [cfc_const, hL, vectorTrace, inner_self_eq_norm_sq_to_K, Measure.real_def, hΩ] using h

theorem vacuumSpectralMeasure_spectrum_ae (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    ∀ᵐ x ∂vacuumSpectralMeasure Ω L hL, x ∈ spectrum ℝ L := by
  apply (ae_map_iff (by fun_prop) (spectrum.isCompact (𝕜 := ℝ) L).measurableSet).2
  exact Filter.Eventually.of_forall fun x => x.property

theorem vacuumSpectralMeasure_support_subset (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    (vacuumSpectralMeasure Ω L hL).support ⊆ spectrum ℝ L :=
  Measure.support_subset_of_isClosed (spectrum.isCompact (𝕜 := ℝ) L).isClosed
    (vacuumSpectralMeasure_spectrum_ae Ω L hL)

theorem vacuumSpectralMeasure_compactSupport (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    IsCompact (vacuumSpectralMeasure Ω L hL).support :=
  (spectrum.isCompact (𝕜 := ℝ) L).of_isClosed_subset Measure.isClosed_support
    (vacuumSpectralMeasure_support_subset Ω L hL)

theorem vacuumSpectralMeasure_ae_norm_bound [Nontrivial H] (Ω : H) (L : H →L[ℂ] H)
    (hL : IsSelfAdjoint L) : ∀ᵐ x ∂vacuumSpectralMeasure Ω L hL, |x| ≤ ‖L‖ :=
  (vacuumSpectralMeasure_spectrum_ae Ω L hL).mono fun _ hx => spectrum.norm_le_norm_of_mem hx

end HaagerupSchultz

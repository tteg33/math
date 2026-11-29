import BishopOperators.ClassicalApplication
import Mathlib.Dynamics.Ergodic.AddCircleAdd

/-! A nontrivial hyperinvariant projection of the phase lift descends to the
irrational Bishop operator using ergodicity of the phase rotation. -/

noncomputable section

namespace BishopOperators

open MeasureTheory Filter TopologicalSpace Set HaagerupSchultz OAI.Invariant233 L2Multiplication
open scoped ENNReal HaagerupSchultz

private abbrev modulation : ClassicalSpace →L[ℂ] ClassicalSpace := multiplier phaseCoordinate

private theorem coordinate_ae :
    phaseCoordinate =ᵐ[volume] fun θ => (AddCircle.toCircle θ : ℂ) := MemLp.coeFn_toLp _

private theorem modulation_bijective : Function.Bijective modulation := by
  let A : ClassicalSpace →L[ℂ] ClassicalSpace := multiplier (star phaseCoordinate)
  have h (v : ClassicalSpace) : A (modulation v) = v ∧ modulation (A v) = v := by
    have hp : ∀ᵐ θ ∂volume, phaseCoordinate θ * (star phaseCoordinate) θ = 1 := by
      filter_upwards [coordinate_ae, Lp.coeFn_star phaseCoordinate] with θ h hz
      rw [hz, Pi.star_apply, h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Circle.norm_coe]
      norm_num
    constructor <;> apply Lp.ext
    · filter_upwards [multiplier_coe (star phaseCoordinate) (modulation v),
        multiplier_coe phaseCoordinate v, hp] with θ ha hb hc
      change multiplier (star phaseCoordinate) (modulation v) θ = v θ
      rw [ha, hb, smul_smul, mul_comm, hc, one_smul]
    · filter_upwards [multiplier_coe phaseCoordinate (A v),
        multiplier_coe (star phaseCoordinate) v, hp] with θ ha hb hc
      change multiplier phaseCoordinate (A v) θ = v θ
      change A v θ = _ at hb
      rw [ha, hb, smul_smul, hc, one_smul]
  exact ⟨Function.LeftInverse.injective (fun v => (h v).1),
    Function.RightInverse.surjective (fun v => (h v).2)⟩

private theorem bishop_modulation (α : UnitAddCircle) (v : ClassicalSpace) :
    bishop α (modulation v) = (AddCircle.toCircle α : ℂ) • modulation (bishop α v) := by
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure UnitAddCircle) α).quasiMeasurePreserving
  filter_upwards [bishop_apply_ae α (modulation v), hp.ae_eq_comp (multiplier_coe phaseCoordinate v),
    hp.ae_eq_comp coordinate_ae, Lp.coeFn_smul (AddCircle.toCircle α : ℂ) (modulation (bishop α v)),
    multiplier_coe phaseCoordinate (bishop α v), bishop_apply_ae α v, coordinate_ae]
    with θ ht h₁ h₂ hs hm hv hz
  change modulation v (θ + α) = _ at h₁
  change phaseCoordinate (θ + α) = _ at h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [ht, h₁, h₂, hs, Pi.smul_apply, hm, hv, hz, AddCircle.toCircle_add, Circle.coe_mul]
  simp only [smul_eq_mul]
  ring

/-- Translation on the phase circle followed by multiplication by the
first Fourier character on the base circle. -/
def skewTranslation (α : UnitAddCircle) : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace :=
  baseMultiplierLift phaseCoordinate * ((phaseTranslation α) : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace)

theorem skewTranslation_coe (α : UnitAddCircle) (f : LiftedClassicalSpace) :
    skewTranslation α f =ᵐ[volume] fun θ => multiplier phaseCoordinate (f (θ + α)) := by
  filter_upwards [modulation.coeFn_compLpL (phaseTranslation α f),
    phaseTranslation_coe α f] with θ h hg
  change skewTranslation α f θ = modulation (phaseTranslation α f θ) at h
  rw [h, hg]

/-- The two phase changes cancel, making the skew translation an ambient
commuting operator for the lifted Bishop operator. -/
theorem skewTranslation_commutes_bishop (α : UnitAddCircle) :
    Commute (skewTranslation α) (phaseLift (bishop α) phaseCoordinate) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure UnitAddCircle) α).quasiMeasurePreserving
  filter_upwards [skewTranslation_coe α (phaseLift (bishop α) phaseCoordinate f),
    hp.ae_eq_comp (phaseLift_coe (bishop α) phaseCoordinate f), hp.ae_eq_comp coordinate_ae,
    phaseLift_coe (bishop α) phaseCoordinate (skewTranslation α f),
    skewTranslation_coe α f, coordinate_ae] with θ hs h₁ h₂ ht hf hz
  change phaseLift (bishop α) phaseCoordinate f (θ + α) = _ at h₁
  change phaseCoordinate (θ + α) = _ at h₂
  change skewTranslation α (phaseLift (bishop α) phaseCoordinate f) θ =
    phaseLift (bishop α) phaseCoordinate (skewTranslation α f) θ
  simp only [Function.comp_apply] at h₁ h₂
  rw [hs, h₁, h₂, ht, hf, hz, AddCircle.toCircle_add, Circle.coe_mul, map_smul,
    bishop_modulation, smul_smul]

private theorem ae_skew_range (α : UnitAddCircle)
    {P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace}
    (hP : IsStarProjection P) (hInv : Hyperinvariant (phaseLift (bishop α) phaseCoordinate) P.range)
    (F : UnitAddCircle → ClassicalSpace →L[ℂ] ClassicalSpace)
    (hr : ∀ f : LiftedClassicalSpace, P f =ᵐ[volume] fun θ => F θ (f θ)) :
    ∀ᵐ θ ∂volume, F θ * (modulation * F (θ + α)) = modulation * F (θ + α) := by
  let := separableSpace_of_countable_hilbertBasis classicalBasis
  have hprod := (ContinuousLinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff
    hP.isIdempotentElem).mp (hInv _ (skewTranslation_commutes_bishop α))
  let d := denseSeq ClassicalSpace
  have hp := (measurePreserving_add_right (volume : Measure UnitAddCircle) α).quasiMeasurePreserving
  have test (i : ℕ) : ∀ᵐ θ ∂volume,
      F θ (modulation (F (θ + α) (d i))) = modulation (F (θ + α) (d i)) := by
    let ξ := Lp.const 2 (volume : Measure UnitAddCircle) (d i)
    have hvec : P (skewTranslation α (P ξ)) = skewTranslation α (P ξ) :=
      congrArg (fun A : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace => A ξ) hprod
    filter_upwards [hr (skewTranslation α (P ξ)), skewTranslation_coe α (P ξ),
      hp.ae_eq_comp (hr ξ), hp.ae_eq_comp (Lp.coeFn_const 2 volume (d i))]
      with θ h₁ h₂ h₃ h₄
    change P ξ (θ + α) = F (θ + α) (ξ (θ + α)) at h₃
    change ξ (θ + α) = d i at h₄
    have he := congrArg (fun f : LiftedClassicalSpace => f θ) hvec
    simpa only [h₁, h₂, h₃, h₄] using he
  filter_upwards [ae_all_iff.mpr test] with θ hθ
  apply DFunLike.coe_injective
  exact (F θ * (modulation * F (θ + α))).continuous.ext_on (denseRange_denseSeq ClassicalSpace)
    (modulation * F (θ + α)).continuous (by rintro _ ⟨i, rfl⟩; exact hθ i)

private theorem ae_skew_nontrivial {α : UnitAddCircle} (hα : Ergodic (· + α))
    {P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace} (h0 : P ≠ 0) (h1 : P ≠ 1)
    (F : UnitAddCircle → ClassicalSpace →L[ℂ] ClassicalSpace)
    (hm : ∀ v, StronglyMeasurable (fun θ => F θ v))
    (hr : ∀ f : LiftedClassicalSpace, P f =ᵐ[volume] fun θ => F θ (f θ))
    (hskew : ∀ᵐ θ ∂volume, F θ * (modulation * F (θ + α)) = modulation * F (θ + α)) :
    ∀ᵐ θ ∂volume, F θ ≠ 0 ∧ F θ ≠ 1 := by
  let := separableSpace_of_countable_hilbertBasis classicalBasis
  let Z : Set UnitAddCircle := {θ | F θ = 0}
  let I : Set UnitAddCircle := {θ | F θ = 1}
  have hZ : Z ≤ᵐ[volume] (· + α) ⁻¹' Z := by
    filter_upwards [hskew] with θ hθ
    intro (hz : F θ = 0)
    rw [hz, zero_mul] at hθ
    apply ContinuousLinearMap.ext
    intro v
    apply modulation_bijective.1
    simpa using (DFunLike.congr_fun hθ v).symm
  have hI : (· + α) ⁻¹' I ≤ᵐ[volume] I := by
    filter_upwards [hskew] with θ hθ
    intro (hi : F (θ + α) = 1)
    rw [hi, mul_one] at hθ
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := modulation_bijective.2 v
    exact DFunLike.congr_fun hθ w
  have haZ : ∀ᵐ θ ∂volume, F θ ≠ 0 := by
    rcases hα.ae_empty_or_univ_of_ae_le_preimage
      (Phase.measurableSet_fibre_eq F hm 0).nullMeasurableSet hZ with hz | hz
    · exact eventuallyEqSet_empty.mp hz
    · exfalso
      apply h0
      apply ContinuousLinearMap.ext
      intro f
      apply Lp.ext
      filter_upwards [eventuallyEqSet_univ.mp hz, hr f, Lp.coeFn_zero ClassicalSpace 2 volume]
        with θ (hθ : F θ = 0) hf hnull
      change P f θ = (0 : LiftedClassicalSpace) θ
      rw [hf, hθ, hnull]
      rfl
  have haI : ∀ᵐ θ ∂volume, F θ ≠ 1 := by
    rcases hα.ae_empty_or_univ_of_preimage_ae_le
      (Phase.measurableSet_fibre_eq F hm 1).nullMeasurableSet hI with hi | hi
    · exact eventuallyEqSet_empty.mp hi
    · exfalso
      apply h1
      apply ContinuousLinearMap.ext
      intro f
      apply Lp.ext
      filter_upwards [eventuallyEqSet_univ.mp hi, hr f] with θ (hθ : F θ = 1) hf
      change P f θ = f θ
      rw [hf, hθ]
      rfl
  exact haZ.and haI

/-- A nontrivial hyperinvariant projection of the irrational lift has an
almost everywhere nonzero proper field of hyperinvariant projections. -/
theorem irrational_bishop_projection_fields (a : ℝ) (ha : Irrational a)
    (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) (hP : IsStarProjection P)
    (h0 : P ≠ 0) (h1 : P ≠ 1)
    (hInv : Hyperinvariant (phaseLift (bishop a) phaseCoordinate) P.range) :
    ∃ F : UnitAddCircle → ClassicalSpace →L[ℂ] ClassicalSpace,
      (∀ v, StronglyMeasurable (fun θ => F θ v)) ∧
      (∀ f : LiftedClassicalSpace, P f =ᵐ[volume] fun θ => F θ (f θ)) ∧
      ∀ᵐ θ ∂volume, (IsStarProjection (F θ) ∧ Hyperinvariant (bishop a) (F θ).range) ∧
        (F θ ≠ 0 ∧ F θ ≠ 1) := by
  have hα : Ergodic (· + (a : UnitAddCircle)) :=
    AddCircle.ergodic_add_right.mpr (AddCircle.denseRange_zsmul_iff.mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha)))
  have hPM := projection_mem_of_hyperinvariant (phaseLift_bishop_mem a) hP hInv
  have hdiag (g : Lp ℂ ∞ (volume : Measure UnitAddCircle)) : Commute P (multiplier g) :=
    VonNeumannAlgebra.mem_commutant_iff.mp (phaseDiagonal_mem_commutant a g) P hPM
  obtain ⟨F, _, hm, hr, hfield⟩ := phase_field_descent classicalBasis (bishop a) phaseCoordinate
    P hP hdiag hInv
  have hne := ae_skew_nontrivial hα h0 h1 F hm hr (ae_skew_range a hP hInv F hr)
  exact ⟨F, hm, hr, hfield.and hne⟩

/-- A nontrivial hyperinvariant projection of the concrete phase lift gives a
closed nonzero proper hyperinvariant subspace for the Bishop operator at every
irrational angle. Ergodicity rules out zero and identity fibres almost everywhere. -/
theorem irrational_bishop_of_lifted_projection (a : ℝ) (ha : Irrational a)
    (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) (hP : IsStarProjection P)
    (h0 : P ≠ 0) (h1 : P ≠ 1)
    (hInv : Hyperinvariant (phaseLift (bishop a) phaseCoordinate) P.range) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      K ≠ ⊥ ∧ K ≠ ⊤ ∧ Hyperinvariant (bishop a) K := by
  obtain ⟨F, _, _, hF⟩ := irrational_bishop_projection_fields a ha P hP h0 h1 hInv
  obtain ⟨θ, ⟨hp, hi⟩, hne⟩ := hF.exists
  obtain ⟨hbot, htop⟩ := range_ne_bot_top hp.isIdempotentElem hne.1 hne.2
  exact ⟨(F θ).range, range_isClosed hp.isIdempotentElem, hbot, htop, hi⟩

end BishopOperators

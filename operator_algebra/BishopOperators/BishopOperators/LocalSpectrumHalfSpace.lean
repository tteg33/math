import BishopOperators.LocalSpectrumDescent
import BishopOperators.FourierModelBase
import Mathlib.Dynamics.Ergodic.Conservative

/-! Poincaré recurrence and the bilateral Fourier shift exclude finite-dimensional
nonzero fibres of every covariant projection for the irrational Bishop lift. -/

noncomputable section

namespace BishopOperators

open MeasureTheory Filter TopologicalSpace Set HaagerupSchultz OAI.Invariant233 L2Multiplication
open scoped ENNReal Topology ComplexConjugate

private abbrev Mχ : ClassicalSpace →L[ℂ] ClassicalSpace := multiplier phaseCoordinate

private theorem modulation_norm (v : ClassicalSpace) : ‖Mχ v‖ = ‖v‖ := by
  have h : ∀ᵐ θ ∂volume, ‖Mχ v θ‖ = ‖v θ‖ := by
    filter_upwards [multiplier_coe phaseCoordinate v, phaseCoordinate_eq_ae] with θ hm hz
    rw [hm, norm_smul, hz, Circle.norm_coe, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.ge))

private theorem lifted_modulation_unitary :
    baseMultiplierLift phaseCoordinate ∈ unitary (LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) := by
  let A : ClassicalSpace →L[ℂ] ClassicalSpace := multiplier (star phaseCoordinate)
  have inverse (v : ClassicalSpace) : A (Mχ v) = v ∧ Mχ (A v) = v := by
    have hc : ∀ᵐ θ ∂volume, phaseCoordinate θ * (star phaseCoordinate) θ = 1 := by
      filter_upwards [phaseCoordinate_eq_ae, Lp.coeFn_star phaseCoordinate] with θ h hz
      rw [hz, Pi.star_apply, h, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    constructor <;> apply Lp.ext
    · filter_upwards [multiplier_coe (star phaseCoordinate) (Mχ v),
        multiplier_coe phaseCoordinate v, hc] with θ hA hM hχ
      change multiplier (star phaseCoordinate) (Mχ v) θ = v θ
      rw [hA, hM, smul_smul, mul_comm, hχ, one_smul]
    · filter_upwards [multiplier_coe phaseCoordinate (A v),
        multiplier_coe (star phaseCoordinate) v, hc] with θ hM hA hχ
      change multiplier phaseCoordinate (A v) θ = v θ
      change A v θ = _ at hA
      rw [hM, hA, smul_smul, hχ, one_smul]
  have hunit : IsUnit (baseMultiplierLift phaseCoordinate) := by
    refine isUnit_iff_exists.mpr ⟨A.compLpL 2 volume, ?_, ?_⟩ <;>
      apply ContinuousLinearMap.ext <;> intro f <;> apply Lp.ext
    · filter_upwards [Mχ.coeFn_compLpL ((A.compLpL 2 volume) f), A.coeFn_compLpL f]
        with θ hM hA
      change Mχ.compLpL 2 volume (A.compLpL 2 volume f) θ = f θ
      rw [hM, hA, (inverse _).2]
    · filter_upwards [A.coeFn_compLpL ((Mχ.compLpL 2 volume) f), Mχ.coeFn_compLpL f]
        with θ hA hM
      change A.compLpL 2 volume (Mχ.compLpL 2 volume f) θ = f θ
      rw [hA, hM, (inverse _).1]
  apply hunit.mem_unitary_of_star_mul_self
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
  intro f
  have h : ∀ᵐ θ ∂volume, ‖baseMultiplierLift phaseCoordinate f θ‖ = ‖f θ‖ := by
    filter_upwards [Mχ.coeFn_compLpL f] with θ hθ
    change Mχ.compLpL 2 volume f θ = _ at hθ
    change ‖Mχ.compLpL 2 volume f θ‖ = ‖f θ‖
    rw [hθ, modulation_norm]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.ge))

private theorem star_commutes_of_unitary {A : Type*} [Monoid A] [StarMul A]
    {S T : A} (hU : S ∈ unitary A) (hC : Commute S T) : Commute (star S) T := by
  show star S * T = T * star S
  calc
    star S * T = star S * T * (S * star S) := by rw [Unitary.mul_star_self_of_mem hU, mul_one]
    _ = star S * (T * S) * star S := by simp only [mul_assoc]
    _ = star S * (S * T) * star S := by rw [hC.eq]
    _ = T * star S := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]

private theorem skew_commutes_projection (α : UnitAddCircle)
    {P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace} (hP : IsStarProjection P)
    (hInv : Hyperinvariant (phaseLift (bishop α) phaseCoordinate) P.range) :
    Commute P (skewTranslation α) := by
  let S := skewTranslation α
  let T := phaseLift (bishop α) phaseCoordinate
  have hU : S ∈ unitary (LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) :=
    mul_mem lifted_modulation_unitary ((Unitary.linearIsometryEquiv.symm (phaseTranslation α)).property)
  have hC : Commute S T := skewTranslation_commutes_bishop α
  have hstar := star_commutes_of_unitary hU hC
  have fix (A : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) (hA : Commute A T) :
      P * (A * P) = A * P :=
    (ContinuousLinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff hP.isIdempotentElem).mp
      (hInv _ hA)
  have hS := congrArg star (fix (star S) hstar)
  simp only [star_mul, star_star, hP.isSelfAdjoint.star_eq] at hS
  exact hS.symm.trans ((mul_assoc ..).trans (fix S hC))

private theorem skew_field_covariance (α : UnitAddCircle)
    {P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace} (hP : IsStarProjection P)
    (hInv : Hyperinvariant (phaseLift (bishop α) phaseCoordinate) P.range)
    (F : UnitAddCircle → ClassicalSpace →L[ℂ] ClassicalSpace)
    (hr : ∀ f : LiftedClassicalSpace, P f =ᵐ[volume] fun θ => F θ (f θ)) :
    ∀ᵐ θ ∂volume, F θ * Mχ = Mχ * F (θ + α) := by
  let := separableSpace_of_countable_hilbertBasis classicalBasis
  let d := denseSeq ClassicalSpace
  have hp := (measurePreserving_add_right (volume : Measure UnitAddCircle) α).quasiMeasurePreserving
  have test (i : ℕ) : ∀ᵐ θ ∂volume, F θ (Mχ (d i)) = Mχ (F (θ + α) (d i)) := by
    let ξ := Lp.const 2 (volume : Measure UnitAddCircle) (d i)
    have hvec : P (skewTranslation α ξ) = skewTranslation α (P ξ) :=
      DFunLike.congr_fun (skew_commutes_projection α hP hInv).eq ξ
    filter_upwards [hr (skewTranslation α ξ), skewTranslation_coe α ξ,
      skewTranslation_coe α (P ξ), hp.ae_eq_comp (hr ξ),
      hp.ae_eq_comp (Lp.coeFn_const 2 volume (d i))] with θ h₁ h₂ h₃ h₄ h₅
    change P ξ (θ + α) = F (θ + α) (ξ (θ + α)) at h₄
    change ξ (θ + α) = d i at h₅
    have he := congrArg (fun f : LiftedClassicalSpace => f θ) hvec
    simpa only [h₁, h₂, h₃, h₄, h₅] using he
  filter_upwards [ae_all_iff.mpr test] with θ hθ
  apply DFunLike.coe_injective
  exact (F θ * Mχ).continuous.ext_on (denseRange_denseSeq ClassicalSpace) (Mχ * F (θ + α)).continuous
    (by rintro _ ⟨i, rfl⟩; exact hθ i)

private def shiftBasis : HilbertBasis ℤ ℂ ClassicalSpace := .ofRepr baseFourier

private theorem modulation_shift (i : ℤ) : Mχ (shiftBasis i) = shiftBasis (i + 1) := by
  apply baseFourier.injective
  apply lp.ext
  funext j
  have h (k : ℤ) : baseFourier (shiftBasis k) = lp.single 2 k (1 : ℂ) :=
    shiftBasis.repr_self k
  rw [baseFourier_character, h, h]
  by_cases hj : j = i + 1
  · subst j
    simp
  · have hji : j - 1 ≠ i := by omega
    simp [lp.single_apply, hj, hji]

private theorem basis_weakly_null (v : ClassicalSpace) :
    Tendsto (fun j : ℤ => inner ℂ v (shiftBasis j)) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (shiftBasis.hasSum_repr v).summable.tendsto_cofinite_zero.norm
  simpa only [norm_smul, shiftBasis.orthonormal.norm_eq_one, mul_one, norm_zero,
    HilbertBasis.repr_apply_apply, norm_inner_symm (shiftBasis _) v] using h

private theorem finite_rank_sends_basis_to_zero (T : ClassicalSpace →L[ℂ] ClassicalSpace)
    (hfin : FiniteDimensional ℂ T.range) :
    Tendsto (fun j : ℤ => T (shiftBasis j)) cofinite (𝓝 0) := by
  let b := stdOrthonormalBasis ℂ T.range
  have hc (i : Fin (Module.finrank ℂ T.range)) :
      Tendsto (fun j : ℤ => inner ℂ (b i : ClassicalSpace) (T (shiftBasis j))) cofinite (𝓝 0) := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using
      basis_weakly_null (T.adjoint (b i))
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hc i).smul_const (b i : ClassicalSpace))
  simp only [zero_smul, Finset.sum_const_zero] at hsum
  convert hsum using 1
  funext j
  let w : T.range := ⟨T (shiftBasis j), shiftBasis j, rfl⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner, w] using
    (congrArg ((↑) : T.range → ClassicalSpace) (b.sum_repr' w)).symm

private theorem finite_rank_implies_zero_ae (α : UnitAddCircle)
    (F : UnitAddCircle → ClassicalSpace →L[ℂ] ClassicalSpace)
    (hm : ∀ v, StronglyMeasurable (fun θ => F θ v))
    (hc : ∀ᵐ θ ∂volume, F θ * Mχ = Mχ * F (θ + α)) :
    ∀ᵐ θ ∂volume, FiniteDimensional ℂ (F θ).range → F θ = 0 := by
  let R : UnitAddCircle → UnitAddCircle := (· + α)
  have hp : MeasurePreserving R volume volume := measurePreserving_add_right volume α
  have hstep : ∀ᵐ θ ∂volume, ∀ j : ℤ, ‖F θ (shiftBasis (j + 1))‖ =
      ‖F (R θ) (shiftBasis j)‖ := by
    filter_upwards [hc] with θ hθ
    intro j
    rw [← modulation_shift, ← modulation_norm (F (R θ) (shiftBasis j))]
    exact congrArg norm (DFunLike.congr_fun hθ (shiftBasis j))
  have iter (n : ℕ) : ∀ᵐ θ ∂volume, ∀ j : ℤ,
      ‖F θ (shiftBasis (j + (n : ℤ)))‖ = ‖F (R^[n] θ) (shiftBasis j)‖ := by
    induction n with
    | zero => exact Eventually.of_forall fun θ j => by simp
    | succ n ih =>
      filter_upwards [hstep, hp.quasiMeasurePreserving.ae ih]
        with θ hθ hnext
      intro j
      change ∀ j : ℤ, ‖F (R θ) (shiftBasis (j + (n : ℤ)))‖ =
        ‖F (R^[n] (R θ)) (shiftBasis j)‖ at hnext
      rw [Nat.cast_succ, ← add_assoc, hθ, hnext, Function.iterate_succ_apply]
  have recur (j : ℤ) (m : ℕ) : ∀ᵐ θ ∂volume,
      1 / ((m : ℝ) + 1) < ‖F θ (shiftBasis j)‖ →
      ∃ᶠ n : ℕ in atTop, 1 / ((m : ℝ) + 1) < ‖F (R^[n] θ) (shiftBasis j)‖ := by
    apply hp.conservative.ae_mem_imp_frequently_image_mem
      (s := {θ | 1 / ((m : ℝ) + 1) < ‖F θ (shiftBasis j)‖})
    exact (measurableSet_lt measurable_const (hm (shiftBasis j)).norm.measurable).nullMeasurableSet
  filter_upwards [ae_all_iff.mpr iter, ae_all_iff.mpr (fun j => ae_all_iff.mpr (recur j))]
    with θ hi hr
  intro hfin
  have hz (j : ℤ) : F θ (shiftBasis j) = 0 := by
    by_contra h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr h)
    have hfrequent := hr j m hm
    have hf : Function.Injective (fun n : ℕ => j + (n : ℤ)) := by
      intro m n h
      exact_mod_cast add_left_cancel h
    have hindex : Tendsto (fun n : ℕ => j + (n : ℤ)) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact hf.tendsto_cofinite
    have hzero := ((finite_rank_sends_basis_to_zero (F θ) hfin).comp hindex).norm
    have hlt : ∀ᶠ n : ℕ in atTop, ‖F θ (shiftBasis (j + (n : ℤ)))‖ < 1 / ((m : ℝ) + 1) :=
      hzero.eventually_lt_const (by simp; positivity)
    exact hfrequent (hlt.mono fun n hlt => by dsimp only; rw [← hi n j]; exact not_lt.mpr hlt.le)
  have hker : (⊤ : Submodule ℂ ClassicalSpace) ≤ (F θ).ker := by
    rw [← shiftBasis.dense_span]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hz j)) (F θ).isClosed_ker
  apply ContinuousLinearMap.ext
  intro v
  exact hker (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ ClassicalSpace))

/-- For irrational angles every nontrivial hyperinvariant projection of the
lift yields a hyperinvariant half-space for the original Bishop operator.
Recurrence of Fourier coefficients rules out finite rank in either fibre. -/
theorem irrational_bishop_halfSpace_of_lifted_projection (a : ℝ) (ha : Irrational a)
    (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) (hP : IsStarProjection P)
    (h0 : P ≠ 0) (h1 : P ≠ 1)
    (hInv : Hyperinvariant (phaseLift (bishop a) phaseCoordinate) P.range) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop a) K := by
  obtain ⟨F, hm, hr, hfield⟩ := irrational_bishop_projection_fields a ha P hP h0 h1 hInv
  have hc := skew_field_covariance a hP hInv F hr
  have hm' (v : ClassicalSpace) : StronglyMeasurable fun θ => (1 - F θ) v :=
    stronglyMeasurable_const.sub (hm v)
  have hc' : ∀ᵐ θ ∂volume, (1 - F θ) * Mχ = Mχ * (1 - F (θ + (a : UnitAddCircle))) := by
    filter_upwards [hc] with θ hθ
    rw [sub_mul, mul_sub, one_mul, mul_one, hθ]
  obtain ⟨θ, ⟨⟨⟨hp, hi⟩, hne⟩, hfin⟩, hfin'⟩ :=
    ((hfield.and (finite_rank_implies_zero_ae a F hm hc)).and
      (finite_rank_implies_zero_ae a (fun θ => 1 - F θ) hm' hc')).exists
  refine ⟨(F θ).range, range_isClosed hp.isIdempotentElem, fun h => hne.1 (hfin h), ?_, hi⟩
  have heq : (F θ).rangeᗮ = (1 - F θ).range :=
    (F θ).orthogonal_range.trans (by
      rw [hp.isSelfAdjoint.adjoint_eq]
      exact LinearMap.IsIdempotentElem.ker_eq_range_one_sub
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp.isIdempotentElem))
  intro h
  exact hne.2 (sub_eq_zero.mp (hfin' (heq ▸ h))).symm

end BishopOperators

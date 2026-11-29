import BishopOperators.BishopApproxSimilarity
import BishopOperators.BishopApproxSimilarityLog
import BishopOperators.BrownRotationIrrational
import BishopOperators.BrownRotationProduct
import BishopOperators.DiskPowerScalar
import BishopOperators.IrrationalFactor
import HaagerupSchultz.SimilarityDrift

/-! The normalized logarithmic drift of every exterior translate has the same
mean as the Brown radial law and no greater second moment than the normal model. -/

noncomputable section

open Filter MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

/-- An exterior translate of the irrational Bishop lift is a unit in the actual algebra. -/
theorem bishop_exterior_unit (θ : ℝ) (hθ : Irrational θ) (z : ℂ) (hz : 1 < ‖z‖) :
    let a : UnitAddCircle := θ
    let T : rotationAlgebra a := ⟨_, phaseLift_bishop_mem a⟩
    IsUnit (algebraMap ℂ _ z - T) := by
  apply spectrum.mem_resolventSet_iff.mp
  apply spectrum.mem_resolventSet_of_spectralRadius_lt
  apply (spectralRadius_phase_bishop_le θ hθ).trans_lt
  change ENNReal.ofReal (Real.exp (-1)) < ‖z‖ₑ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le |>.2
    ((Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)).trans_lt hz)

/-- The upper energy inequality for the vacuum Lyapunov vector of an exterior translate. -/
theorem bishop_exterior_drift_norm_le_normal (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hτ : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a)
    (z : ℂ) (hz : 1 < ‖z‖) {v : LiftedClassicalSpace}
    (hv : Tendsto (fun n => normalizedLogPower
      (z • (1 : PhaseOperator) - phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate)
      n phaseVacuum) atTop (𝓝 v)) :
    ‖v‖ ≤ ‖normalizedLogPower (z • (1 : PhaseOperator) - (Real.exp (-1) : ℂ) •
      phaseLift (rotate (θ : UnitAddCircle)) phaseCoordinate) 1 phaseVacuum‖ := by
  let a : UnitAddCircle := θ
  let M := rotationAlgebra a
  let T : M := ⟨_, phaseLift_bishop_mem a⟩
  let U := phaseLift (rotate a) phaseCoordinate
  let N := (Real.exp (-1) : ℂ) • U
  let B : M := algebraMap ℂ M z - T
  let : Nontrivial LiftedClassicalSpace := (irrational_rotation_factor θ hθ).1.1
  have hu : IsUnit (B : PhaseOperator) := (bishop_exterior_unit θ hθ z hz).map M.toStarSubalgebra.subtype
  obtain ⟨C, hC, hc, hcs⟩ := bishop_approx_normal_similarity θ hθ
  let P k := ((↑(C k)⁻¹ * T * ↑(C k) : M) : PhaseOperator)
  have hn : ‖N‖ ≤ 1 := by
    rw [show ‖N‖ = _ from norm_smul _ _, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      CStarRing.norm_of_mem_unitary (phaseLift_rotate_unitary_ambient a), mul_one]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have ht := logGram_translate_tendsto_of_contractions (P := P) (N := N) hC hn hc hcs z hz phaseVacuum
  have ht' : Tendsto (fun k => ‖normalizedLogPower (z • (1 : PhaseOperator) - P k) 1 phaseVacuum‖)
      atTop (𝓝 ‖normalizedLogPower (z • (1 : PhaseOperator) - N) 1 phaseVacuum‖) := by
    simpa only [norm_normalizedLogPower_apply, pow_one, Nat.cast_one, mul_one, logGramLength]
      using ht.norm.div_const 2
  apply ge_of_tendsto' ht'
  intro k
  let c := (C k).val
  let d := (C k).inv
  have hcd : c*d = 1 := (C k).val_inv
  have hdc : d*c = 1 := (C k).inv_val
  have hvc : (d : PhaseOperator)*(B : PhaseOperator)*(c : PhaseOperator) =
      z • (1 : PhaseOperator) - P k := by
    have he : d * B * c = z • (1:M) - d*T*c := by
      simp only [B, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm,
        mul_one, smul_mul_assoc, hdc]
    exact congrArg Subtype.val he
  rw [← hvc]
  exact norm_drift_le_similar_oneStep τ phaseVacuum hτ B.property hu d.property c.property
    (congrArg Subtype.val hdc) (congrArg Subtype.val hcd) hv

private theorem drift_mean_of_determinant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} [Nontrivial M] (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    (B : M) (hB : IsUnit B) {r : ℝ} (hr : 0 < r)
    (hd : fugledeKadisonDeterminant τ B = ENNReal.ofReal r)
    {v : H} (hv : Tendsto (fun n => normalizedLogPower (B : H →L[ℂ] H) n Ω) atTop (𝓝 v)) :
    (inner ℂ Ω v).re = Real.log r := by
  let i : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
  have power (n : ℕ) (hn : 0 < n) :
      (inner ℂ Ω (normalizedLogPower (B : H →L[ℂ] H) n Ω)).re = Real.log r := by
    let a := B ^ n
    have ha : IsUnit a := hB.pow n
    have hdet := (fugledeKadisonDeterminant_of_isUnit τ a ha).symm.trans (determinant_pow τ B n)
    rw [hd] at hdet
    have hreal := congrArg (fun t : ℝ≥0∞ => Real.log t.toReal) hdet
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, Real.log_pow] at hreal
    have hmap := map_log_gram_of_unit i continuous_subtype_val a ha
    rw [hτ] at hreal
    change (inner ℂ Ω (i (CFC.log (star a*a)) Ω)).re / 2 = n * Real.log r at hreal
    rw [hmap] at hreal
    have hinner (s : ℝ) (x : H) : (inner ℂ Ω (s • x)).re = s * (inner ℂ Ω x).re := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; simp [Complex.mul_re]
    rw [normalizedLogPower, smul_apply, hinner]
    change (2*(n:ℝ))⁻¹ * (inner ℂ Ω (CFC.log (star (i a)*i a) Ω)).re = Real.log r
    field_simp [show (n:ℝ) ≠ 0 by positivity]
    linarith
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := Ω)).inner hv)
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (power n hn).symm

private theorem determinant_neg_eq {A : Type*} [CStarAlgebra A] (τ : TracialState A) (x : A) :
    fugledeKadisonDeterminant τ (-x) = fugledeKadisonDeterminant τ x := by
  simpa only [neg_one_smul, norm_neg, norm_one, ENNReal.ofReal_one, one_mul] using
    fugledeKadisonDeterminant_smul τ (-1 : ℂ) x

set_option maxHeartbeats 1200000 in
/-- The first moment of the logarithmic drift for the exterior translate is exactly log|z|. -/
theorem bishop_exterior_drift_mean (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hτ : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a)
    (z : ℂ) (hz : 1 < ‖z‖) {v : LiftedClassicalSpace}
    (hv : Tendsto (fun n => normalizedLogPower
      (z • (1 : PhaseOperator) - phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate)
      n phaseVacuum) atTop (𝓝 v)) :
    (inner ℂ phaseVacuum v).re = Real.log ‖z‖ := by
  let a : UnitAddCircle := θ
  let M := rotationAlgebra a
  let T : M := ⟨_, phaseLift_bishop_mem a⟩
  let : Nontrivial M := nontrivial_of_tracialState τ
  let B : M := algebraMap ℂ M z - T
  have hd := bishop_irrational_shifted_determinant θ hθ τ hτ z
  have hdet : fugledeKadisonDeterminant τ B = ENNReal.ofReal ‖z‖ := by
    have he : B = -(T - algebraMap ℂ M z) := (neg_sub _ _).symm
    refine (congrArg (fugledeKadisonDeterminant τ) he).trans ((determinant_neg_eq τ _).trans ?_)
    exact hd.trans (congrArg ENNReal.ofReal (max_eq_right
      ((Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)).trans hz.le)))
  have hBi : IsUnit B := bishop_exterior_unit θ hθ z hz
  have hτ' (X : M) : τ X = inner ℂ phaseVacuum ((X : PhaseOperator) phaseVacuum) := hτ X
  have hv' : Tendsto (fun n => normalizedLogPower (B : PhaseOperator) n phaseVacuum) atTop (𝓝 v) := hv
  exact drift_mean_of_determinant (M := M) τ phaseVacuum hτ' B hBi (zero_lt_one.trans hz) hdet hv'

end BishopOperators

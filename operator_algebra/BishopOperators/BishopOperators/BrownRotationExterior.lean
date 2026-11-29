import BishopOperators.VacuumGauge
import OAI.Analysis.IrrationalRotation.Operators.TracialLogNormSquare
import OAI.Analysis.IrrationalRotation.Spectral.TracialInvertibleDeterminant
import OAI.Analysis.IrrationalRotation.Spectral.DeterminantHomogeneity
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shifted determinants outside the spectral radius

The gauge symmetry annihilates every strictly positive trace moment. Beyond
the spectral radius, the norm-convergent geometric series then annihilates the
logarithmic derivative of the normalized determinant along a path from the
identity. This determines the entire exterior potential of the Bishop lift.
-/

noncomputable section

open Filter MeasureTheory OAI.Invariant233
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A]

theorem trace_pow_zero_of_gauge (τ : TracialState A) (T : A)
    (hg : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A, (∀ B, τ (e B) = τ B) ∧ e T = c • T)
    (n : ℕ) (hn : 0 < n) : τ (T ^ n) = 0 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  have hc' : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg c) hn.ne').mp (by
    simpa only [norm_pow, norm_neg, norm_one] using congrArg (‖·‖) hc)
  obtain ⟨e, he, hT⟩ := hg c hc'
  have hx := he (T ^ n)
  rw [map_pow, hT, smul_pow, hc, neg_one_smul, map_neg] at hx
  linear_combination -hx / 2

private theorem summable_scaled_powers (T : A) {z : ℂ}
    (hs : spectralRadius ℂ T < ENNReal.ofReal ‖z‖) :
    Summable fun n : ℕ => ‖(z⁻¹ • T) ^ n‖ := by
  have hz : 0 < ‖z‖ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hs)
  have hfin := lt_of_lt_of_le hs le_top
  have hr : (spectralRadius ℂ T).toReal < ‖z‖ := by
    rwa [← ENNReal.toReal_ofReal hz.le, ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top]
  obtain ⟨q, hq, hqz⟩ := exists_between hr
  have hqp := ENNReal.toReal_nonneg.trans_lt hq
  have hq' : spectralRadius ℂ T < ENNReal.ofReal q := by
    rwa [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_lt_ofReal_iff hqp]
  have he := (tendsto_order.mp (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)).2 _ hq'
  apply (summable_geometric_of_lt_one (div_nonneg hqp.le hz.le) ((div_lt_one hz).mpr hqz)
    ).of_norm_bounded_eventually_nat
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' := (ENNReal.ofReal_lt_ofReal_iff hqp).mp hn
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg (T ^ n)) _) hn'.le n
  simp only [one_div, Real.rpow_inv_natCast_pow (norm_nonneg (T ^ n)) hnpos.ne'] at hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), smul_pow, norm_smul, norm_pow,
    norm_inv, div_eq_inv_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem scaled_geometric_sum (a : A) (ha : Summable fun n : ℕ => ‖a ^ n‖)
    (s : ℂ) (hs : ‖s‖ ≤ 1) :
    Summable (fun n : ℕ => (s • a) ^ n) := by
  apply ha.of_norm_bounded
  intro n
  rw [smul_pow, norm_smul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg s) hs)

private theorem geometric_isUnit (a : A) (h : Summable fun n : ℕ => a ^ n) : IsUnit (1 - a) :=
  ⟨⟨1 - a, ∑' n : ℕ, a ^ n, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩, rfl⟩

private theorem trace_geometric_inverse_mul (τ : TracialState A) (a : A)
    (hm : ∀ n : ℕ, 0 < n → τ (a ^ n) = 0) (s : ℂ)
    (h : Summable fun n : ℕ => (s • a) ^ n) :
    τ (Ring.inverse (1 - s • a) * a) = 0 := by
  let u : Aˣ := ⟨1 - s • a, ∑' n : ℕ, (s • a) ^ n, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩
  have hu : Ring.inverse (1 - s • a) = ∑' n : ℕ, (s • a) ^ n := Ring.inverse_unit u
  change τ.toContinuousLinearMap _ = 0
  rw [hu, ← h.tsum_mul_right a, τ.toContinuousLinearMap.map_tsum (h.mul_right a)]
  have hz (n : ℕ) : τ.toContinuousLinearMap ((s • a) ^ n * a) = 0 := by
    simp only [smul_pow, smul_mul_assoc, ← pow_succ, map_smul, hm _ n.succ_pos, smul_zero]
  simp only [hz, tsum_zero]

theorem determinant_one_sub_of_summable_powers [Nontrivial A] (τ : TracialState A) (a : A)
    (ha : Summable fun n : ℕ => ‖a ^ n‖) (hm : ∀ n : ℕ, 0 < n → τ (a ^ n) = 0) :
    fugledeKadisonDeterminant τ (1 - a) = 1 := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let b (t : ℝ) := 1 - Real.sin t • a
  let db (t : ℝ) := -(Real.cos t • a)
  let F (t : ℝ) := (τ (CFC.log (star (b t) * b t))).re
  have hs (t : ℝ) : Summable (fun n : ℕ => ((Real.sin t : ℂ) • a) ^ n) := by
    apply scaled_geometric_sum a ha
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one t
  have hu (t : ℝ) : IsUnit (b t) := by
    simpa only [b, Complex.coe_smul] using geometric_isUnit _ (hs t)
  have hb (t : ℝ) : HasDerivAt b (db t) t :=
    ((Real.hasDerivAt_sin t).smul_const a).const_sub 1
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have hder := CFCLogSeries.hasDerivAt_re_trace_log_normSquare τ hu hb (x := t)
      (by dsimp [db]; fun_prop)
    have hz := trace_geometric_inverse_mul τ a hm _ (hs t)
    simp only [Complex.coe_smul] at hz
    have hz' : τ (Ring.inverse (b t) * db t) = 0 := by
      change τ.toContinuousLinearMap (Ring.inverse (1 - Real.sin t • a) * -(Real.cos t • a)) = 0
      rw [mul_neg, mul_smul_comm, map_neg, τ.toContinuousLinearMap.map_smul_of_tower, hz,
        smul_zero, neg_zero]
    simpa only [F, hz', Complex.zero_re, mul_zero] using hder
  have hconst := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) (Real.pi / 2) 0
  have hlog : (τ (CFC.log (star (1 - a) * (1 - a)))).re = 0 := by
    simpa [F, b, Real.sin_pi_div_two, CFC.log_one] using hconst
  rw [fugledeKadisonDeterminant_of_isUnit τ _ (geometric_isUnit _ ha.of_norm), hlog]
  simp

/-- Vanishing positive moments determine the whole exterior of the spectral disk. -/
theorem determinant_sub_scalar_of_moments_zero [Nontrivial A] (τ : TracialState A) (T : A)
    (hm : ∀ n : ℕ, 0 < n → τ (T ^ n) = 0) {z : ℂ}
    (hs : spectralRadius ℂ T < ENNReal.ofReal ‖z‖) :
    fugledeKadisonDeterminant τ (T - algebraMap ℂ A z) = ENNReal.ofReal ‖z‖ := by
  have hz : z ≠ 0 := norm_pos_iff.mp (ENNReal.ofReal_pos.mp (bot_le.trans_lt hs))
  have hfac : T - algebraMap ℂ A z = (-z) • (1 - z⁻¹ • T) := by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz]
    simp [Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg, add_comm]
  rw [hfac, fugledeKadisonDeterminant_smul, norm_neg,
    determinant_one_sub_of_summable_powers τ _ (summable_scaled_powers T hs), mul_one]
  intro n hn
  rw [smul_pow, map_smul, hm _ hn, smul_zero]

/-- Normalization of a trace separates zero from one. -/
theorem nontrivial_of_tracialState (τ : TracialState A) : Nontrivial A :=
  nontrivial_of_ne (0 : A) 1 (by
    intro he
    exact zero_ne_one ((τ.toContinuousLinearMap.map_zero.symm.trans (congrArg τ he)).trans τ.map_one))

/-- The determinant of the shifted classical lift equals the shift modulus at
every point outside its spectral radius. -/
theorem bishop_determinant_exterior (α : UnitAddCircle) (τ : TracialState (rotationAlgebra α))
    (hv : ∀ a : rotationAlgebra α, τ a = vectorTrace phaseVacuum a) {z : ℂ}
    (hs : spectralRadius ℂ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) < ENNReal.ofReal ‖z‖) :
    fugledeKadisonDeterminant τ
      ((⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) - algebraMap ℂ _ z) = ENNReal.ofReal ‖z‖ := by
  let : Nontrivial (rotationAlgebra α) := nontrivial_of_tracialState τ
  exact determinant_sub_scalar_of_moments_zero τ _
    (trace_pow_zero_of_gauge τ _ (bishop_tracial_gauge α τ hv)) hs

end BishopOperators

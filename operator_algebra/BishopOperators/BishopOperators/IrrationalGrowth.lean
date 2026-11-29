import BishopOperators.LogWeightApprox
import BishopOperators.RationalClassical
import BishopOperators.RotationAlgebra
import HaagerupSchultz.SpectralTrace
import OAI.Analysis.IrrationalRotation.Rotation.UniformRotationAverage
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! Uniform upper bounds on powers of the irrational Bishop operator and its phase lift. -/

noncomputable section

namespace BishopOperators

open Filter MeasureTheory Finset
open scoped Topology ENNReal

private theorem weight_norm_le_exp_upper (k : ℕ) (x : UnitAddCircle) :
    (AddCircle.equivIco 1 0 x).val ≤ Real.exp (upperLogWeight k x) := by
  let t := (AddCircle.equivIco 1 0 x).val
  have hnorm : ‖weight x‖ = t := by
    simp [t, weight, Complex.norm_real, Real.norm_of_nonneg (AddCircle.equivIco 1 0 x).property.1]
  change t ≤ _
  rcases (AddCircle.equivIco 1 0 x).property.1.eq_or_lt with ht | ht
  · change 0 = t at ht
    exact ht ▸ (Real.exp_pos _).le
  · rw [← Real.exp_log (show 0 < t from ht)]
    apply Real.exp_le_exp.mpr
    simpa only [hnorm] using log_weight_le_upper k x

/-- Every exponential rate above the geometric mean bounds the products
uniformly in their starting point once the orbit segment is long enough. -/
theorem eventually_circleProduct_le (θ : ℝ) (hθ : Irrational θ) {b : ℝ} (hb : -1 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ x : UnitAddCircle,
      circleProduct (θ : UnitAddCircle) n x ≤ Real.exp b ^ n := by
  obtain ⟨k, hk⟩ := (tendsto_integral_upperLogWeight.eventually_lt_const hb).exists
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)
  rw [hvol] at hk
  let f := upperLogWeight k
  let m := ∫ x, f x ∂AddCircle.haarAddCircle
  have havg := OAI.InvariantProjection.UniformRotationAverage.tendstoUniformly_real hθ f
  have hε : 0 < b - m := sub_pos.mpr hk
  filter_upwards [(Metric.tendstoUniformly_iff.mp havg) _ hε, eventually_gt_atTop (0 : ℕ)]
    with n hn hnpos
  intro x
  have ha := hn x
  rw [Real.dist_eq] at ha
  have ha' := (abs_lt.mp ha).1
  change -(b - m) < m - (n : ℝ)⁻¹ * (∑ i ∈ range n, f ((fun y : UnitAddCircle => y + θ)^[i] x)) at ha'
  simp only [add_right_iterate] at ha'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hs : ∑ i ∈ range n, f (x + i • (θ : UnitAddCircle)) ≤ n * b := by
    have h := (div_lt_iff₀ hn').mp (show (∑ i ∈ range n, f (x + i • (θ : UnitAddCircle))) / n < b by
      rw [div_eq_inv_mul]; linarith)
    linarith
  calc
    circleProduct (θ : UnitAddCircle) n x ≤ ∏ i ∈ range n, Real.exp (f (x + i • (θ : UnitAddCircle))) :=
      Finset.prod_le_prod₀ (fun i _ => (AddCircle.equivIco 1 0 (x + i • (θ : UnitAddCircle))).property.1)
        (fun i _ => weight_norm_le_exp_upper k _)
    _ = Real.exp (∑ i ∈ range n, f (x + i • (θ : UnitAddCircle))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (n * b) := Real.exp_le_exp.mpr hs
    _ = _ := Real.exp_nat_mul _ _

private theorem norm_bishop_power_le (α : UnitAddCircle) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, circleProduct α n x ≤ B) : ‖bishop α ^ n‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  have hrot := measurePreserving_add_right (volume : Measure UnitAddCircle) (n • α)
  let g := Lp.compMeasurePreserving (fun x => x + n • α) hrot f
  have hg : ‖g‖ = ‖f‖ := Lp.norm_compMeasurePreserving _ _
  rw [← hg]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bishop_power_apply_ae α n f, Lp.coeFn_compMeasurePreserving f hrot] with x hp hx
  change g x = f (x + n • α) at hx
  have hpos : 0 ≤ circleProduct α n x := Finset.prod_nonneg (fun i _ => (AddCircle.equivIco 1 0 _).property.1)
  rw [hp, hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem eventually_norm_bishop_pow_le (θ : ℝ) (hθ : Irrational θ) {b : ℝ} (hb : -1 < b) :
    ∀ᶠ n : ℕ in atTop, ‖bishop (θ : UnitAddCircle) ^ n‖ ≤ Real.exp b ^ n :=
  (eventually_circleProduct_le θ hθ hb).mono fun _ hn =>
    norm_bishop_power_le _ _ (pow_nonneg (Real.exp_pos _).le _) hn

theorem phaseLift_pow_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (n : ℕ) (f : Lp E 2 (volume : Measure UnitAddCircle)) :
    (phaseLift T phaseCoordinate ^ n) f =ᵐ[volume] fun x => phaseCoordinate x ^ n • ((T ^ n) (f x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [phaseLift_coe T phaseCoordinate ((phaseLift T phaseCoordinate ^ n) f), ih] with x hh hx
    rw [pow_succ', pow_succ' T, pow_succ' (phaseCoordinate x)]
    change (phaseLift T phaseCoordinate) ((phaseLift T phaseCoordinate ^ n) f) x =
      (phaseCoordinate x * phaseCoordinate x ^ n) • T ((T ^ n) (f x))
    rw [hh, hx, map_smul, smul_smul]

theorem norm_phaseLift_pow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (n : ℕ) : ‖phaseLift T phaseCoordinate ^ n‖ ≤ ‖T ^ n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hz : phaseCoordinate =ᵐ[volume] fun x => (AddCircle.toCircle x : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [phaseLift_pow_ae T n f, hz] with x h hx
  rw [h, norm_smul, norm_pow, hx, Circle.norm_coe, one_pow, one_mul]
  exact (T ^ n).le_opNorm _

theorem eventually_norm_phase_bishop_pow_le (θ : ℝ) (hθ : Irrational θ) {b : ℝ} (hb : -1 < b) :
    ∀ᶠ n : ℕ in atTop, ‖phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate ^ n‖ ≤ Real.exp b ^ n :=
  (eventually_norm_bishop_pow_le θ hθ hb).mono fun _ hn => (norm_phaseLift_pow_le _ _).trans hn

private theorem radius_le_of_power_bounds {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A)
    (h : ∀ b : ℝ, -1 < b → ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ Real.exp b ^ n) :
    spectralRadius ℂ a ≤ ENNReal.ofReal (Real.exp (-1)) := by
  obtain ⟨b, _, hb, hb'⟩ := exists_seq_strictAnti_tendsto (-1 : ℝ)
  apply ge_of_tendsto' ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hb')
  intro k
  apply le_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a)
  filter_upwards [h (b k) (hb k), eventually_gt_atTop (0 : ℕ)] with n hn hpos
  apply ENNReal.ofReal_le_ofReal
  rw [one_div, Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (Real.exp_pos _).le
    (Nat.cast_pos.mpr hpos : 0 < (n : ℝ)), Real.rpow_natCast]
  exact hn

/-- The spectrum of an irrational Bishop operator lies in the closed disk
whose radius is the geometric mean of its coefficient. -/
theorem spectralRadius_bishop_le (θ : ℝ) (hθ : Irrational θ) :
    spectralRadius ℂ (bishop (θ : UnitAddCircle)) ≤ ENNReal.ofReal (Real.exp (-1)) :=
  radius_le_of_power_bounds _ (fun _ hb => eventually_norm_bishop_pow_le θ hθ hb)

open scoped HaagerupSchultz in
/-- The same upper bound inside the concrete rotation algebra, where the
Fuglede–Kadison determinant of the lifted operator is computed. -/
theorem spectralRadius_phase_bishop_le (θ : ℝ) (hθ : Irrational θ) :
    spectralRadius ℂ (⟨_, phaseLift_bishop_mem (θ : UnitAddCircle)⟩ :
      rotationAlgebra (θ : UnitAddCircle)) ≤ ENNReal.ofReal (Real.exp (-1)) :=
  radius_le_of_power_bounds _ (fun _ hb => eventually_norm_phase_bishop_pow_le θ hθ hb)

end BishopOperators

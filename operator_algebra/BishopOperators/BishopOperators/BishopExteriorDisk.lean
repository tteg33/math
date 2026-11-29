import BishopOperators.BishopNormalEnergy
import BishopOperators.AngularDiskBoundary
import BishopOperators.HalfPlaneExhaustion
import BishopOperators.AngularPowerGain
import BishopOperators.BrownRotationConcrete
import HaagerupSchultz.LogPowerConvergence
import HaagerupSchultz.StopLossDistribution
import HaagerupSchultz.VacuumSpectralCut

/-! The scalar law of the normalized Gram logarithms for exterior translates
of the irrational Bishop lift, and the trace of its prescribed half-mass disk. -/

noncomputable section

open Filter Set MeasureTheory Real HaagerupSchultz OAI.Invariant233
open scoped ENNReal NNReal Topology HaagerupSchultz

namespace BishopOperators

private theorem spectral_first_moment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : H) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) :
    (∫ x, x ∂vacuumSpectralMeasure Ω L hL) = (vectorTrace Ω L).re := by
  rw [integral_vacuumSpectralMeasure Ω L hL (fun x : ℝ => x) (by fun_prop), cfc_id' ℝ L hL]

private theorem angular_logDistance_bounded {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R < ‖z‖) :
    ∀ᵐ w ∂angularProbability R,
      |log ‖w-z‖| ≤ max (-(log (‖z‖-R))) (log (R+‖z‖)) := by
  filter_upwards [angularProbability_sphere_ae R hR.le] with w hw
  have hw' := mem_sphere_zero_iff_norm.mp hw
  have hlo : ‖z‖-R ≤ ‖w-z‖ := by simpa only [hw', norm_sub_rev z w] using norm_sub_norm_le z w
  have hhi : ‖w-z‖ ≤ R+‖z‖ := (norm_sub_le w z).trans_eq (by rw [hw'])
  have ha := log_le_log (sub_pos.mpr hz) hlo
  have hb := log_le_log ((sub_pos.mpr hz).trans_le hlo) hhi
  apply abs_le.mpr
  exact ⟨by linarith [le_max_left (-(log (‖z‖-R))) (log (R+‖z‖))],
    hb.trans (le_max_right _ _)⟩

set_option maxHeartbeats 1800000 in
/-- For an exterior translate, the vacuum distribution of the growth limit is the
image of angular probability under log distance from the center. -/
theorem bishop_exterior_logLaw (θ : ℝ) (hθ : Irrational θ) (z : ℂ) (hz : 1 < ‖z‖)
    (L : PhaseOperator) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower
      (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate - algebraMap ℂ PhaseOperator z) n x)
      atTop (𝓝 (L x))) {C : ℝ}
    (hC : ∀ n, ‖normalizedLogPower
      (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate - algebraMap ℂ PhaseOperator z) n‖ ≤ C) :
    vacuumSpectralMeasure phaseVacuum L hL =
      (angularProbability (exp (-1))).map (fun w => log ‖w-z‖) := by
  let α : UnitAddCircle := θ
  let T : rotationAlgebra α := ⟨_,phaseLift_bishop_mem α⟩
  let R := exp (-1)
  let τ := irrationalBishopTrace θ hθ
  have hτ (A : rotationAlgebra α) : τ A = vectorTrace phaseVacuum A := rfl
  have hfac := irrational_rotation_factor θ hθ
  let : Nontrivial LiftedClassicalSpace := hfac.1.1
  have hv := hfac.2.2.1
  let μ := angularProbability R
  let ν := vacuumSpectralMeasure phaseVacuum L hL
  let : IsProbabilityMeasure ν := vacuumSpectralMeasure_probability _ _ _ hv
  have hR : 0 < R := exp_pos _
  have hR1 : R ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hu := (bishop_exterior_unit θ hθ z hz).neg
  have hu' : IsUnit ((T - algebraMap ℂ _ z : rotationAlgebra α) : PhaseOperator) := by
    have hh : IsUnit (T - algebraMap ℂ _ z) := by simpa only [neg_sub] using hu
    exact hh.map (rotationAlgebra α).toStarSubalgebra.subtype
  have hconv' : Tendsto (fun n => normalizedLogPower
      (z • (1:PhaseOperator) - (T:PhaseOperator)) n phaseVacuum) atTop (𝓝 (L phaseVacuum)) := by
    have he : z • (1:PhaseOperator) - (T:PhaseOperator) = -((T:PhaseOperator)-algebraMap ℂ _ z) := by
      rw [neg_sub,Algebra.algebraMap_eq_smul_one]
    simpa only [he,normalizedLogPower_neg] using (show Tendsto (fun n => normalizedLogPower
       ((T:PhaseOperator)-algebraMap ℂ _ z) n phaseVacuum) _ _ from hconv phaseVacuum)
  have hm : (∫ w, log ‖w-z‖ ∂μ) = ∫ x, x ∂ν := by
    rw [show (∫ w, log ‖w-z‖ ∂μ) = log ‖z‖ from (integral_angular_log_norm_sub hR z).trans
      (by rw [max_eq_right (hR1.trans hz.le)])]
    change _ = ∫ x, x ∂vacuumSpectralMeasure phaseVacuum L hL
    rw [spectral_first_moment phaseVacuum L hL]
    exact (bishop_exterior_drift_mean θ hθ τ hτ z hz hconv').symm
  have hen : (∫ x, x^2 ∂ν) ≤ ∫ w, (log ‖w-z‖)^2 ∂μ := by
    rw [show (∫ x, x^2 ∂ν) = ‖L phaseVacuum‖^2 from integral_sq_vacuumSpectralMeasure _ _ _]
    simpa only [norm_sub_rev z] using bishop_exterior_drift_secondMoment_le θ hθ τ hτ z hz hconv'
  have horder (t : ℝ) : stopLoss μ (fun w => log ‖w-z‖) t ≤ stopLoss ν id t := by
    change _ ≤ ∫ x, max (x-t) 0 ∂vacuumSpectralMeasure phaseVacuum L hL
    rw [integral_vacuumSpectralMeasure _ _ _ _ (by fun_prop)]
    exact angular_stopLoss_le_limit_trace τ phaseVacuum hv hτ T hR
      (bishop_irrational_shifted_determinant θ hθ τ hτ) z hu' L hL hconv hC t
  have hf : Measurable (fun w : ℂ => log ‖w-z‖) := by fun_prop
  let K := max (max (-(log (‖z‖-R))) (log (R+‖z‖))) ‖L‖
  have hb : ∀ᵐ w ∂μ, |log ‖w-z‖| ≤ K :=
    (angular_logDistance_bounded hR (hR1.trans_lt hz)).mono fun _ h => h.trans (le_max_left _ _)
  have hc : ∀ᵐ x ∂ν, |x| ≤ K :=
    (vacuumSpectralMeasure_ae_norm_bound _ _ _).mono fun _ h => h.trans (le_max_right _ _)
  have hdist := map_eq_of_stopLoss_eq hf measurable_id
    (Integrable.of_bound hf.aestronglyMeasurable K hb)
    (Integrable.of_bound measurable_id.aestronglyMeasurable K hc)
    (stopLoss_eq_of_moments hf measurable_id hb hc horder hm hen)
  simpa [Measure.map_id] using hdist.symm

set_option maxHeartbeats 1800000 in
/-- The actual radial projection on every exterior continuity disk has trace equal
to its angular Brown mass. -/
theorem bishop_exterior_disk_trace (θ : ℝ) (hθ : Irrational θ)
    (z : ℂ) (hz : 1 < ‖z‖) (r : ℝ≥0) (hr : 0 < r)
    :
    projectionTrace (irrationalBishopTrace θ hθ)
      (radialProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) z r) =
      angularProbability (exp (-1)) (Metric.closedBall z (r : ℝ)) := by
  let α : UnitAddCircle := θ
  let M := rotationAlgebra α
  let T : M := ⟨_,phaseLift_bishop_mem α⟩
  let τ := irrationalBishopTrace θ hθ
  let B := T - algebraMap ℂ M z
  have fac := irrational_rotation_factor θ hθ
  let : Nontrivial LiftedClassicalSpace := fac.1.1
  have hU : IsUnit B := by simpa [B,neg_sub] using (bishop_exterior_unit θ hθ z hz).neg
  have hu := hU.map M.toStarSubalgebra.subtype
  have hv (a : M) : τ a = vectorTrace phaseVacuum a := rfl
  obtain ⟨L,_,hL,hconv,C,hC⟩ := normalizedLogPower_strong_convergence B.property hu
    phaseVacuum fac.2.2 τ hv
  have he := bishop_exterior_logLaw θ hθ z hz L hL hconv hC
  have hm : Measurable (fun w : ℂ => log ‖w-z‖) := by fun_prop
  have hzn : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz).ne'
  have hboundary := angularProbability_exteriorSphere_null (exp_pos (-1)) hzn (r : ℝ)
  have hatom : vacuumSpectralMeasure phaseVacuum L hL {log (r:ℝ)} = 0 := by
    rw [he, Measure.map_apply hm (measurableSet_singleton _)]
    exact (angularProbability_logDistance_eq _ (exp_pos _) z r hr).trans hboundary
  have h := radialProjection_trace_eq_vacuumSpectralMeasure τ phaseVacuum hv T.property z
    (log (r:ℝ)) L hu hL hconv hC hatom
  rw [he,Measure.map_apply hm measurableSet_Iic] at h
  have er : (⟨exp (log (r:ℝ)), (exp_pos _).le⟩ : ℝ≥0) = r :=
    NNReal.eq (exp_log (show 0 < (r:ℝ) from hr))
  rw [er] at h
  exact h.trans (angularProbability_logDistance_le _ (exp_pos _) z r hr)

/-- The specified disk centered at 2i has radial projection of trace one half. -/
theorem bishop_halfMassDisk_trace (θ : ℝ) (hθ : Irrational θ) :
    projectionTrace (irrationalBishopTrace θ hθ)
      (radialProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) (2*Complex.I)
        ⟨√(2^2+(exp (-1))^2), Real.sqrt_nonneg _⟩) = 1/2 := by
  let r : ℝ≥0 := ⟨√(2^2+(exp (-1))^2), sqrt_nonneg _⟩
  have hz : 1 < ‖(2:ℂ)*Complex.I‖ := by norm_num [norm_mul]
  have hr : 0 < r := by change 0 < √(2^2+(exp (-1))^2); positivity
  exact (bishop_exterior_disk_trace θ hθ _ hz r hr).trans
    (angularProbability_halfMassDisk _ 2 (exp_pos _) (by norm_num))

/-- The traces of disks exhausting the upper half-plane give the lower bound for the
canonical closed span of all its interior radial subspaces. -/
theorem bishop_upper_mass_le (θ : ℝ) (hθ : Irrational θ) :
    angularProbability (exp (-1)) upperHalfPlane ≤ projectionTrace (irrationalBishopTrace θ hθ)
      (diskProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) upperHalfPlane) := by
  apply upper_mass_le_diskProjection_trace _ _ phaseVacuum (fun _ => rfl)
  intro n
  apply bishop_exterior_disk_trace θ hθ _ _ _ (exhaustionRadius_pos n)
  have he : exhaustionCenter n = (((n:ℝ)+2 : ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [exhaustionCenter]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end BishopOperators

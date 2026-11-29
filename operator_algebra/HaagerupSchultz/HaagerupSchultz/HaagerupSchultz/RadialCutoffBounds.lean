import HaagerupSchultz.RadialSpectralLimit
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Operator and vector-state bounds for the actual orthogonal radial projection
in terms of continuous functions of the strong limit. These bounds do not
assume a formula for the trace of the projection. -/

open Filter
open scoped Topology InnerProductSpace

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- Lower and upper continuous ramps bound the actual radial projection in
operator order. The lower ramp may end at the threshold itself. -/
theorem radialAtLog_ramp_order {S L : H →L[ℂ] H} (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) {a b c d e : ℝ}
    (hbc : b < c) (hca : c ≤ a) (had : a < d) (hde : d < e) :
    cfc (logCutoffRamp b c) L ≤ (radialAtLog S a).starProjection ∧
      (radialAtLog S a).starProjection ≤ cfc (logCutoffRamp d e) L := by
  let K := radialAtLog S a
  let P := K.starProjection
  let F := cfc (logCutoffRamp b c) L
  let G := cfc (logCutoffRamp d e) L
  have hp : IsStarProjection P := isStarProjection_starProjection
  have hf : IsSelfAdjoint F := cfc_predicate _ L
  have hg : IsSelfAdjoint G := cfc_predicate _ L
  have hF : F ≤ 1 := (cfc_le_one_iff _ L (continuous_ramp b c).continuousOn hL).mpr
    (fun t _ => (ramp_mem b c t).2)
  have hG : 0 ≤ G := cfc_nonneg (fun t _ => (ramp_mem d e t).1)
  have hPF : P * F = F := by
    apply ContinuousLinearMap.ext
    intro x
    apply K.starProjection_eq_self_iff.mpr
    apply radialAtLog_mono S hca
    exact low_cutoff_mem hS hL hconv hC c (continuous_ramp b c)
      (fun t => by rw [Real.norm_of_nonneg (ramp_mem b c t).1]; exact (ramp_mem b c t).2)
      (fun _ ht => ramp_zero hbc ht) x
  have hFP : F * P = F := by
    simpa only [star_mul, hf.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hPF
  have hGP : G * P = P := by
    apply ContinuousLinearMap.ext
    intro x
    exact logCutoffRamp_fix hS hL hconv hC had hde (K.starProjection_apply_mem x)
  have hPG : P * G = P := by
    simpa only [star_mul, hg.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hGP
  constructor
  · have h := star_left_conjugate_nonneg (sub_nonneg.mpr hF) P
    rw [hp.isSelfAdjoint.star_eq, mul_sub, mul_one, hPF, sub_mul, hp.isIdempotentElem.eq, hFP] at h
    exact sub_nonneg.mp h
  · have h := star_left_conjugate_nonneg hG (1-P)
    rw [star_sub, star_one, hp.isSelfAdjoint.star_eq, sub_mul, one_mul, hPG, mul_sub, mul_one,
      sub_mul, hGP, hp.isIdempotentElem.eq, sub_self, sub_zero] at h
    exact sub_nonneg.mp h

omit [CompleteSpace H] [Nontrivial H] in
theorem form_le_of_operator_le {A B : H →L[ℂ] H} (h : A ≤ B) (x : H) :
    (inner ℂ x (A x)).re ≤ (inner ℂ x (B x)).re := by
  have hh := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
  change 0 ≤ (inner ℂ x ((B-A) x)).re at hh
  simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hh

/-- The two ramp expectations enclose the radial dimension for a trace vector.
The same comparison holds for the vector state at any vector `Ω`. -/
theorem radialAtLog_ramp_sandwich {S L : H →L[ℂ] H} (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) {a b c d e : ℝ}
    (hbc : b < c) (hca : c ≤ a) (had : a < d) (hde : d < e) (Ω : H) :
    (inner ℂ Ω (cfc (logCutoffRamp b c) L Ω)).re ≤
        (inner ℂ Ω ((radialAtLog S a).starProjection Ω)).re ∧
      (inner ℂ Ω ((radialAtLog S a).starProjection Ω)).re ≤
        (inner ℂ Ω (cfc (logCutoffRamp d e) L Ω)).re := by
  have hr := radialAtLog_ramp_order hS hL hconv hC hbc hca had hde
  exact ⟨form_le_of_operator_le hr.1 Ω, form_le_of_operator_le hr.2 Ω⟩

end HaagerupSchultz

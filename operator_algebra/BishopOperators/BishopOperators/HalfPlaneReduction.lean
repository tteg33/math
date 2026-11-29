import BishopOperators.HalfPlanePadded
import HaagerupSchultz.RadialScaling

/-! The normalization for a disk strictly inside the upper half-plane and
the corresponding comparison with a fixed half-mass radial projection. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233
open scoped Topology NNReal ENNReal HaagerupSchultz

namespace BishopOperators

/-- The bottom boundary point gives the strict margin for an entire closed
disk contained in the open upper half-plane. -/
theorem radius_lt_im_of_closedBall_subset_upper (z : ℂ) (r : ℝ≥0)
    (hD : Metric.closedBall z (r : ℝ) ⊆ upperHalfPlane) : (r : ℝ) < z.im := by
  have hm : z - (r : ℂ)*Complex.I ∈ Metric.closedBall z (r : ℝ) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    simp
  have h := hD hm
  change 0 < (z - (r : ℂ)*Complex.I).im at h
  simpa only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, sub_pos] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- A faithful tracial vector separates the algebra. -/
theorem faithfulTracialVector_separating {Ω : H} (h : IsFaithfulTracialVector M Ω) (a : M)
    (ha : (a : H →L[ℂ] H) Ω = 0) : a = 0 := by
  let A : H →L[ℂ] H := a
  have hm : star A * A ∈ M := (star a * a).property
  have hv : vectorTrace Ω (star A * A) = 0 := by
    change inner ℂ Ω (star A (A Ω)) = 0
    rw [show A Ω = 0 from ha, map_zero, inner_zero_right]
  have hz := h.2.2 (star A*A) hm (ContinuousLinearMap.nonneg_iff_isPositive.mp (star_mul_self_nonneg A)) hv
  exact Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff A).mp hz)

/-- Normalize at any strictly intermediate radius. The padded quotient has
the original scalar t on the invariant summand before scaling and identity
on this summand afterwards. -/
theorem diskSubspace_upper_le_of_normalized_padded (T : M) (w : ℂ) (R : ℝ≥0)
    (hzero : ∀ (z : ℂ) (r : ℝ≥0) (t : ℝ), 0 < t → (r : ℝ) < t → t ≤ z.im →
      let p := radialProjection T.property w R
      let s := (t : ℂ)⁻¹
      let A := (1-p)*(s • (T-algebraMap ℂ M z))*(1-p) + (1:ℂ) • p
      radialSubmodule (A : H →L[ℂ] H) (‖s‖₊*r) = ⊥) :
    diskSubspace (T:H →L[ℂ] H) upperHalfPlane ≤
      radialSubmodule ((T:H →L[ℂ] H)-algebraMap ℂ _ w) R := by
  apply diskSubspace_le_of_padded_quotients_zero
  intro z r hr hD
  let t := ((r:ℝ)+z.im)/2
  have h := radius_lt_im_of_closedBall_subset_upper z r hD
  have hrt : (r:ℝ)<t := by dsimp [t]; linarith
  have ht : 0<t := r.2.trans_lt hrt
  have htz : t≤z.im := by dsimp [t]; linarith
  have htc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨(t:ℂ), ?_⟩
  let p := radialProjection T.property w R
  let B := (1-p)*(T-algebraMap ℂ M z)*(1-p)+(t:ℂ) • p
  let s := (t:ℂ)⁻¹
  change radialSubmodule (B:H →L[ℂ] H) r = ⊥
  have he : s • B = (1-p)*(s • (T-algebraMap ℂ M z))*(1-p)+(1:ℂ) • p := by
    simp only [B, s, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ htc]
  rw [← radialSubmodule_smul (B:H →L[ℂ] H) r (inv_ne_zero htc)]
  change radialSubmodule ((s • B : M) : H →L[ℂ] H) (‖s‖₊*r) = ⊥
  rw [he]
  exact hzero z r t ht hrt htz

/-- For the chosen normalization the small disk has radius strictly below one. -/
theorem normalizedRadius_lt_one (r : ℝ≥0) (t : ℝ) (ht : 0<t) (hrt : (r:ℝ)<t) :
    ((‖(t:ℂ)⁻¹‖₊*r : ℝ≥0) : ℝ) < 1 := by
  change ‖(t:ℂ)⁻¹‖ * (r:ℝ) < 1
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le, ← div_eq_inv_mul]
  exact (div_lt_one ht).mpr hrt

/-- If the disk span lies inside a half-trace projection and has the matching
lower bound then it has exactly this trace. -/
theorem diskProjection_trace_eq_of_sandwich (T : M) (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (U : Set ℂ) (w : ℂ) (R : ℝ≥0) (d : ℝ≥0∞)
    (hlo : d ≤ projectionTrace τ (diskProjection T.property U))
    (hhi : projectionTrace τ (radialProjection T.property w R) = d)
    (hle : diskSubspace (T:H →L[ℂ] H) U ≤ radialSubmodule ((T:H →L[ℂ] H)-algebraMap ℂ _ w) R) :
    projectionTrace τ (diskProjection T.property U) = d := by
  apply le_antisymm _ hlo
  rw [← hhi]
  apply ENNReal.ofReal_le_ofReal
  rw [hτ, hτ]
  have h := (ContinuousLinearMap.le_def.mp
    (Submodule.starProjection_le_starProjection_iff.mpr hle)).re_inner_nonneg_right Ω
  simp only [sub_apply, inner_sub_right] at h
  exact sub_nonneg.mp h

/-- Ordered projections with equal faithful trace coincide, including the
orthogonal projections onto the two closed spaces in the half-plane comparison. -/
theorem starProjections_eq_of_le_of_projectionTrace_eq (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (hf : IsFaithfulTracialVector M Ω) (p q : M)
    (hp : IsStarProjection (p:H →L[ℂ] H)) (hq : IsStarProjection (q:H →L[ℂ] H))
    (hle : (p:H →L[ℂ] H) ≤ (q:H →L[ℂ] H))
    (he : projectionTrace τ p = projectionTrace τ q) : p = q := by
  have hnon (a : M) (h : IsStarProjection (a:H →L[ℂ] H)) : 0 ≤ (τ a).re := by
    rw [hτ]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp h.nonneg).re_inner_nonneg_right Ω
  have hre : (τ p).re = (τ q).re := by
    simpa only [projectionTrace, ENNReal.toReal_ofReal (hnon p hp), ENNReal.toReal_ofReal (hnon q hq)]
      using congrArg ENNReal.toReal he
  let D := (q:H →L[ℂ] H)-(p:H →L[ℂ] H)
  have hD : D.IsPositive := ContinuousLinearMap.le_def.mp hle
  have hv : vectorTrace Ω D = 0 := by
    apply Complex.ext
    · change (inner ℂ Ω ((q:H →L[ℂ] H) Ω - (p:H →L[ℂ] H) Ω)).re = 0
      rw [inner_sub_right, Complex.sub_re]
      exact sub_eq_zero.mpr (by simpa only [hτ, vectorTrace] using hre.symm)
    · exact (Complex.nonneg_iff.mp (hD.inner_nonneg_right Ω)).2.symm
  exact Subtype.ext (sub_eq_zero.mp (hf.2.2 D (q-p).property hD hv)).symm

end BishopOperators

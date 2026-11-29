import BishopOperators.BishopFlatteningFamily
import HaagerupSchultz.NormalHalfPlane
import Mathlib.Analysis.CStarAlgebra.Hom

/-! The unit-scaled lower compression of the normal Bishop model is expansive
for every disk strictly inside the upper half-plane. -/

noncomputable section

open HaagerupSchultz
open scoped HaagerupSchultz

namespace BishopOperators

theorem normalBishopLift_star_commute (a : UnitAddCircle) :
    Commute (star (normalBishopLift a)) (normalBishopLift a) := by
  let U := phaseLift (rotate a) phaseCoordinate
  have hu := phaseLift_rotate_unitary_ambient a
  have h : Commute (star U) U := (Unitary.star_mul_self_of_mem hu).trans (Unitary.mul_star_self_of_mem hu).symm
  unfold normalBishopLift
  rw [star_smul]
  exact (h.smul_left _).smul_right _

theorem normalBishopLift_apply_norm (a : UnitAddCircle) (x : LiftedClassicalSpace) :
    ‖normalBishopLift a x‖ = Real.exp (-1) * ‖x‖ := by
  unfold normalBishopLift
  rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ContinuousLinearMap.norm_map_of_mem_unitary (phaseLift_rotate_unitary_ambient a)]

/-- In the ambient Hilbert space, norm expansion is precisely the lower Gram bound. -/
theorem one_le_gram_of_norm_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : H →L[ℂ] H) (hb : ∀ x, ‖x‖ ≤ ‖B x‖) :
    1 ≤ star B * B := by
  apply ContinuousLinearMap.le_def.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨(IsSelfAdjoint.star_mul_self B).sub (IsSelfAdjoint.one _), fun x => ?_⟩
  change 0 ≤ (inner ℂ (B.adjoint (B x) - x) x).re
  rw [inner_sub_left, Complex.sub_re, ContinuousLinearMap.adjoint_inner_left]
  have hf (u : H) : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hf, hf]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)

private theorem lowerGram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : H →L[ℂ] H) (R : ℝ) (hn : Commute (star N) N)
    (hR : ∀ x, ‖N x‖ = R*‖x‖) (z : ℂ) (t : ℝ) (ht : 0<t) (htz : t≤z.im) :
    let p := (normalHalfSpace N R).starProjection
    let q := 1-p
    let Q := q * ((t:ℂ)⁻¹ • (N-algebraMap ℂ _ z)) * q + (1:ℂ) • p
    (1 : H →L[ℂ] H) ≤ star Q * Q := by
  let p := (normalHalfSpace N R).starProjection
  let q := 1-p
  let A := N-algebraMap ℂ _ z
  have htC : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hreal : ‖(t:ℂ)‖ = t := (Complex.norm_real _).trans (Real.norm_of_nonneg ht.le)
  have he : q*((t:ℂ)⁻¹ • A)*q + (1:ℂ) • p = (t:ℂ)⁻¹ • (q*A*q + (t:ℂ) • p) := by
    simp only [smul_add, smul_smul, inv_mul_cancel₀ htC, mul_smul_comm, smul_mul_assoc]
  apply one_le_gram_of_norm_expand
  intro x
  change ‖x‖ ≤ ‖(q*((t:ℂ)⁻¹ • A)*q + (1:ℂ) • p) x‖
  rw [he, smul_apply, norm_smul, norm_inv, hreal, ← div_eq_inv_mul, le_div_iff₀ ht, mul_comm ‖x‖]
  exact normal_lower_padded_expansive hn R hR z (t:ℂ) ht.le htz hreal.ge x

/-- The normal lower block padded by one on the other summand has Gram at least one.
In particular the logarithmic truncation at one disappears. -/
theorem normalBishop_lowerGram (a : UnitAddCircle) (z : ℂ) (t : ℝ) (ht : 0<t) (htz : t≤z.im) :
    let N := normalBishopLift a
    let p := (normalHalfSpace N (Real.exp (-1))).starProjection
    let q := 1-p
    let Q := q * ((t:ℂ)⁻¹ • (N-algebraMap ℂ _ z)) * q + (1:ℂ) • p
    (1 : PhaseOperator) ≤ star Q * Q :=
  lowerGram _ _ (normalBishopLift_star_commute a) (normalBishopLift_apply_norm a) z t ht htz

/-- The same expanding Gram inequality for the actual translated radial projection
and normal model, after including the rotation algebra into all bounded operators. -/
theorem normalBishop_radial_lowerGram (a : UnitAddCircle) (N : rotationAlgebra a)
    (hN : (N : PhaseOperator) = normalBishopLift a) (z : ℂ) (t : ℝ) (ht : 0<t) (htz : t≤z.im) :
    let p := radialProjection N.property (2*Complex.I) (normalHalfRadius (Real.exp (-1)))
    let q := 1-p
    let Q : rotationAlgebra a := q*((t:ℂ)⁻¹ • (N-algebraMap ℂ _ z))*q + (1:ℂ) • p
    (1 : PhaseOperator) ≤ star (Q : PhaseOperator) * (Q : PhaseOperator) := by
  have hn : Commute (star (N : PhaseOperator)) (N : PhaseOperator) :=
    hN.symm ▸ normalBishopLift_star_commute a
  have hr (x : LiftedClassicalSpace) : ‖(N : PhaseOperator) x‖ = Real.exp (-1) * ‖x‖ :=
    (congrArg (fun A : PhaseOperator => ‖A x‖) hN).trans (normalBishopLift_apply_norm a x)
  exact lowerGram (N : PhaseOperator) _ hn hr z t ht htz

end BishopOperators

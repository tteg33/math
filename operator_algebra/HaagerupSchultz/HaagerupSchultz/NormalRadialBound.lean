import HaagerupSchultz.Radial
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! For a normal operator, the orthogonal complement of its radial subspace at r
has singular values at least r. The positive part of r²I−S*S supplies an exact
spectral cutoff without a discontinuous functional calculus. -/

noncomputable section
open Filter
open scoped Topology NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonality to the normal radial space bounds the norm of one iterate from below. -/
theorem radial_orthogonal_norm_le {S : H →L[ℂ] H} (hS : Commute (star S) S) (r : ℝ≥0)
    {x : H} (hx : x ∈ (radialSubmodule S r)ᗮ) : (r : ℝ) * ‖x‖ ≤ ‖S x‖ := by
  let X : H →L[ℂ] H := algebraMap ℝ _ ((r:ℝ)^2) - star S * S
  have hX : IsSelfAdjoint X :=
    (IsSelfAdjoint.algebraMap _ (.all _)).sub (.star_mul_self _)
  let A := X⁺
  have hA : 0 ≤ A := CFC.posPart_nonneg _
  have hXde : A - X⁻ = X := CFC.posPart_sub_negPart X hX
  have hXA : X * A = A*A := by
    calc
      _ = (A-X⁻)*A := congrArg (fun Y => Y*A) hXde.symm
      _ = A*A := by rw [sub_mul, CFC.negPart_mul_posPart X, sub_zero]
  have hcomm : Commute A S := by
    have hXS : Commute X S := (Algebra.commute_algebraMap_left ((r:ℝ)^2) S).sub_left
      (hS.mul_left (Commute.refl S))
    exact hXS.cfcₙ_real _
  have form (y : H) : (inner ℂ y (X y)).re = (r:ℝ)^2 * ‖y‖^2 - ‖S y‖^2 := by
    change (inner ℂ y ((r:ℝ)^2 • y - S.adjoint (S y))).re = _
    rw [inner_sub_right, Complex.sub_re, ContinuousLinearMap.adjoint_inner_right,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hs (v : H) : (inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hs, hs]
  have hsingle (v : H) : ‖S (A v)‖ ≤ r * ‖A v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg r.2 (norm_nonneg _))).mp
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right (A v)
    have hv : X (A v) = A (A v) := DFunLike.congr_fun hXA v
    have h' : 0 ≤ (inner ℂ (A v) (X (A v))).re := hv ▸ h
    rw [form] at h'
    rw [mul_pow]
    exact sub_nonneg.mp h'
  have hin (v : H) : A v ∈ radialSubmodule S r := by
    have hb (n : ℕ) : ‖(S^n) (A v)‖ ≤ (r:ℝ)^n * ‖A v‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hv : A ((S^n) v) = (S^n) (A v) := DFunLike.congr_fun (hcomm.pow_right n).eq v
        rw [pow_succ' S, pow_succ' (r:ℝ), mul_apply_eq_comp, mul_assoc]
        exact (hv ▸ hsingle ((S^n) v)).trans (mul_le_mul_of_nonneg_left ih r.2)
    refine ⟨fun _ => A v, tendsto_const_nhds, fun s hs => Asymptotics.isBigO_iff.mpr ⟨‖A v‖, ?_⟩⟩
    filter_upwards with n
    rw [Real.norm_of_nonneg (pow_nonneg (r.2.trans hs.le) _), mul_comm ‖A v‖]
    exact (hb n).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.2 hs.le n) (norm_nonneg _))
  have hzero : A x = 0 := by
    have hi := (Submodule.mem_orthogonal _ _).mp hx _ (hin (A x))
    have hv := hA.isSelfAdjoint.isSymmetric (A x) x
    exact inner_self_eq_zero.mp (hv.symm.trans hi)
  have hneg := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg X)).re_inner_nonneg_right x
  change 0 ≤ (inner ℂ x (X⁻ x)).re at hneg
  have hx' : X x = -(X⁻ x) := by
    exact (DFunLike.congr_fun hXde.symm x).trans (by rw [sub_apply, hzero, zero_sub])
  have hf := form x
  rw [hx', inner_neg_right, Complex.neg_re] at hf
  apply (sq_le_sq₀ (mul_nonneg r.2 (norm_nonneg x)) (norm_nonneg _)).mp
  rw [mul_pow]
  exact sub_nonpos.mp (hf ▸ neg_nonpos.mpr hneg)

end HaagerupSchultz

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Normalized logarithms record the exact singular growth of invertible powers. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The logarithm of the singular values of the nth power, divided by n.
At n = 0 the expression is set to zero by real inversion. -/
def normalizedLogPower (S : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (2 * (n : ℝ))⁻¹ • CFC.log (star (S ^ n) * S ^ n)

/-- Changing the sign of an operator leaves every powered Gram logarithm unchanged. -/
@[simp] theorem normalizedLogPower_neg (S : H →L[ℂ] H) (n : ℕ) :
    normalizedLogPower (-S) n = normalizedLogPower S n := by
  obtain h | h := Nat.even_or_odd n
  · simp [normalizedLogPower, h.neg_pow]
  · simp [normalizedLogPower, h.neg_pow]

theorem normalizedLogPower_selfAdjoint (S : H →L[ℂ] H) (n : ℕ) :
    IsSelfAdjoint (normalizedLogPower S n) := by
  unfold normalizedLogPower
  exact (IsSelfAdjoint.all _).smul IsSelfAdjoint.log

/-- After exponentiating at scale n, the normalized logarithm has the same
norm on each vector as the nth power. -/
theorem norm_pow_apply_eq_exp_normalizedLogPower (S : H →L[ℂ] H) (hS : IsUnit S)
    {n : ℕ} (hn : n ≠ 0) (x : H) :
    ‖(S ^ n) x‖ = ‖cfc (fun t : ℝ => Real.exp ((n : ℝ) * t)) (normalizedLogPower S n) x‖ := by
  let L := normalizedLogPower S n
  let E := cfc (fun t : ℝ => Real.exp ((n : ℝ) * t)) L
  have hL : IsSelfAdjoint L := normalizedLogPower_selfAdjoint S n
  have hE : IsSelfAdjoint E := cfc_predicate _ _
  have hpos : IsStrictlyPositive (star (S ^ n) * S ^ n) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨star_mul_self_nonneg _, (hS.pow n).star.mul (hS.pow n)⟩
  have hscale : (2 * (n : ℝ)) • L = CFC.log (star (S ^ n) * S ^ n) := by
    dsimp [L, normalizedLogPower]
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn)), one_smul]
  have heq : star E * E = star (S ^ n) * S ^ n := by
    rw [hE.star_eq]
    change cfc _ L * cfc _ L = _
    rw [← cfc_mul (fun t : ℝ => Real.exp ((n : ℝ) * t))
      (fun t : ℝ => Real.exp ((n : ℝ) * t)) L (by fun_prop) (by fun_prop)]
    calc
      _ = cfc (fun t : ℝ => Real.exp ((2 * (n : ℝ)) * t)) L := by
        congr 1
        funext t
        rw [← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [cfc_comp_const_mul _ Real.exp L Real.continuous_exp.continuousOn hL, hscale, CFC.real_exp_eq_normedSpace_exp,
          CFC.exp_log _ hpos]
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left]
  change Real.sqrt ((inner ℂ ((star (S ^ n) * S ^ n) x) x).re) =
    Real.sqrt ((inner ℂ ((star E * E) x) x).re)
  rw [heq]

end HaagerupSchultz

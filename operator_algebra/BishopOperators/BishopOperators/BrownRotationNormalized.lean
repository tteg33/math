import BishopOperators.BrownRotationIrrational
import BishopOperators.BrownRotationProductPath

/-!
# An invertible normalization for the irrational Bishop lift

Write B=1−sL, where s=(2+‖L‖)⁻¹. This ensures that the straight segment
from 1 to B lies in the invertibles. All powers have determinant one, and
the shifted determinant retains the circular Bishop law.
-/

noncomputable section

open MeasureTheory OAI.Invariant233
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

/-- A positive scaling which places the lift strictly inside the unit norm ball. -/
def bishopScale (α : UnitAddCircle) : ℝ :=
  (2 + ‖(⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α)‖)⁻¹

theorem bishopScale_pos (α : UnitAddCircle) : 0 < bishopScale α := by
  unfold bishopScale
  positivity

theorem bishopScale_le_one (α : UnitAddCircle) : bishopScale α ≤ 1 := by
  unfold bishopScale
  rw [inv_le_one₀ (by positivity)]
  linarith [norm_nonneg (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α)]

private theorem norm_inv_scale_lt_one {A : Type*} [CStarAlgebra A] (T : A) :
    ‖(((2 + ‖T‖)⁻¹ : ℝ) : ℂ) • T‖ < 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < 2 + ‖T‖)).mpr
  linarith

private theorem norm_scaled_bishop_lt_one (α : UnitAddCircle) :
    ‖(bishopScale α : ℂ) • (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α)‖ < 1 :=
  norm_inv_scale_lt_one _

/-- The invertible translate of the rescaled phase lift. -/
def normalizedBishop (α : UnitAddCircle) : rotationAlgebra α :=
  1 - (bishopScale α : ℂ) • (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α)

theorem normalizedBishop_isUnit (α : UnitAddCircle) : IsUnit (normalizedBishop α) :=
  isUnit_one_sub_of_norm_lt_one (norm_scaled_bishop_lt_one α)

private theorem affine_shift_factor {A : Type*} [CStarAlgebra A] (T : A) {s : ℝ}
    (hs : 0 < s) (z : ℂ) :
    1 - (s : ℂ) • T - algebraMap ℂ A z =
      (-(s : ℂ)) • (T - algebraMap ℂ A ((1 - z) / (s : ℂ))) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have halg : (s : ℂ) • algebraMap ℂ A ((1 - z) / (s : ℂ)) = 1 - algebraMap ℂ A z := by
    rw [Algebra.smul_def, ← map_mul, mul_div_cancel₀ _ hs', map_sub, map_one]
  rw [neg_smul, smul_sub, halg]
  abel

private theorem determinant_affine_shift {A : Type*} [CStarAlgebra A] (τ : TracialState A)
    (T : A) {s R : ℝ} (hs : 0 < s)
    (hT : ∀ z : ℂ, fugledeKadisonDeterminant τ (T - algebraMap ℂ A z) =
      ENNReal.ofReal (max R ‖z‖)) (z : ℂ) :
    fugledeKadisonDeterminant τ (1 - (s : ℂ) • T - algebraMap ℂ A z) =
      ENNReal.ofReal (max (s * R) ‖1 - z‖) := by
  rw [affine_shift_factor T hs, fugledeKadisonDeterminant_smul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hs.le, hT, ← ENNReal.ofReal_mul hs.le, mul_max_of_nonneg _ _ hs.le,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_div_cancel₀ _ hs.ne']

/-- Exact shifted determinant of the normalized Bishop lift. -/
theorem normalizedBishop_shifted_determinant (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hv : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a) (z : ℂ) :
    fugledeKadisonDeterminant τ (normalizedBishop (θ : UnitAddCircle) - algebraMap ℂ _ z) =
      ENNReal.ofReal (max (bishopScale (θ : UnitAddCircle) * Real.exp (-1)) ‖1 - z‖) :=
  determinant_affine_shift τ _ (bishopScale_pos _) (bishop_irrational_shifted_determinant θ hθ τ hv) z

/-- The normalization places zero outside the Brown circle and fixes the determinant at one. -/
theorem normalizedBishop_determinant (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hv : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a) :
    fugledeKadisonDeterminant τ (normalizedBishop (θ : UnitAddCircle)) = 1 := by
  have hR : bishopScale (θ : UnitAddCircle) * Real.exp (-1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (bishopScale_le_one _) (Real.exp_pos _).le).trans
      (by simp)
  simpa only [map_zero, sub_zero, norm_one, max_eq_right hR, ENNReal.ofReal_one] using
    normalizedBishop_shifted_determinant θ hθ τ hv 0

/-- Right multiplication by the normalized Bishop operator is multiplicative
for the Fuglede–Kadison determinant on invertible elements. -/
theorem determinant_mul_normalizedBishop (α : UnitAddCircle) (τ : TracialState (rotationAlgebra α))
    (a : rotationAlgebra α) (ha : IsUnit a) :
    fugledeKadisonDeterminant τ (a * normalizedBishop α) =
      fugledeKadisonDeterminant τ a * fugledeKadisonDeterminant τ (normalizedBishop α) := by
  let : Nontrivial (rotationAlgebra α) := nontrivial_of_tracialState τ
  let x := (bishopScale α : ℂ) • (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α)
  let g (t : ℝ) := 1 - Real.sin t • x
  let dg (t : ℝ) := -(Real.cos t • x)
  have hu (t : ℝ) : IsUnit (g t) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg x) (Real.abs_sin_le_one _)).trans_lt (norm_scaled_bishop_lt_one α)
  have hd (t : ℝ) : HasDerivAt g (dg t) t := ((Real.hasDerivAt_sin t).smul_const x).const_sub 1
  have h := determinant_mul_of_unit_path τ ha g dg hu hd (by dsimp [dg]; fun_prop)
    (t₀ := 0) (t₁ := Real.pi / 2) (by simp [g])
  simpa only [g, x, normalizedBishop, Real.sin_pi_div_two, one_smul] using h

/-- Every nonnegative power of B has determinant one. -/
theorem normalizedBishop_pow_determinant (θ : ℝ) (hθ : Irrational θ)
    (τ : TracialState (rotationAlgebra (θ : UnitAddCircle)))
    (hv : ∀ a : rotationAlgebra (θ : UnitAddCircle), τ a = vectorTrace phaseVacuum a) (n : ℕ) :
    fugledeKadisonDeterminant τ (normalizedBishop (θ : UnitAddCircle) ^ n) = 1 := by
  induction n with
  | zero =>
    rw [pow_zero, fugledeKadisonDeterminant_of_isUnit τ _ isUnit_one]
    simp [CFC.log_one]
  | succ n ih =>
    rw [pow_succ, determinant_mul_normalizedBishop _ τ _ ((normalizedBishop_isUnit _).pow n),
      ih, normalizedBishop_determinant θ hθ τ hv, one_mul]

end BishopOperators

import HaagerupSchultz.DiskDimensionGeodesic
import HaagerupSchultz.LogResolventDerivative

/-! The exponential metric inequality for a represented tracial state,
and its application to consecutive powers of an invertible operator. -/

open MeasureTheory Filter OAI.Invariant233 NormedSpace
open scoped Topology InnerProductSpace HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- The displacement of logarithms along an invertible positive congruence
is at most the tracial norm of the driving selfadjoint operator. -/
theorem norm_log_congruence_sub_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {A L : H →L[ℂ] H} (hA : A ∈ M) (hAU : IsUnit A)
    (hL : L ∈ M) (hsa : IsSelfAdjoint L) :
    ‖(CFC.log (star A * exp L * A)) Ω - (CFC.log (star A * A)) Ω‖ ≤ ‖L Ω‖ := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  let E := fun t : ℝ => exp ((t/2) • L)
  let C := fun t => E t * A
  let X := fun t : ℝ => star A * exp (t • L) * A
  let D := fun t : ℝ => star A * (exp (t • L) * L) * A
  have hhalf (t : ℝ) : E t * E t = exp (t • L) := by
    rw [show E t * E t = exp ((t/2) • L + (t/2) • L) from (exp_add_of_commute (Commute.refl _)).symm,
      ← add_smul, add_halves]
  have hs (t : ℝ) : star (E t) = E t :=
    (show IsSelfAdjoint ((t/2) • L) by simp [IsSelfAdjoint, star_smul, hsa.star_eq]).exp.star_eq
  have hc (t : ℝ) : Commute L (E t) := ((Commute.refl L).smul_right (t/2)).exp_right
  have hm (t : ℝ) : C t ∈ M := by
    apply M.mul_mem _ hA
    apply NormedSpace.exp_mem (R := ℂ) (s := M) (inferInstance : IsClosed (M : Set (H →L[ℂ] H)))
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact M.toStarSubalgebra.smul_mem hL _
  have hU (t : ℝ) : IsUnit (C t) := by
    let := invertibleExp ((t/2) • L)
    exact (isUnit_of_invertible (E t)).mul hAU
  have hX (t : ℝ) : X t = star (C t) * C t := by
    simp only [X, C, star_mul, hs, mul_assoc]
    rw [← mul_assoc (E t) (E t), hhalf]
  have hD (t : ℝ) : D t = star (C t) * L * C t := by
    have hp : E t * E t * L = E t * L * E t := by
      calc
        E t * E t * L = E t * (E t * L) := mul_assoc _ _ _
        _ = E t * (L * E t) := congrArg (E t * ·) (hc t).eq.symm
        _ = E t * L * E t := (mul_assoc _ _ _).symm
    calc
      D t = star A * (E t * E t * L) * A := by rw [hhalf]
      _ = star (C t) * L * C t := by rw [hp]; simp only [C, star_mul, hs, mul_assoc]
  have hpos (t : ℝ) : IsStrictlyPositive (X t) := by
    rw [hX t]
    exact ⟨star_mul_self_nonneg _, (hU t).star.mul (hU t)⟩
  have derivX (t : ℝ) : HasDerivAt X (D t) t :=
    ((hasDerivAt_exp_smul_const L t).const_mul (star A)).mul_const A
  have expCont : Continuous (fun t : ℝ => exp (t • L)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const L t).continuousAt
  have contD : Continuous D := (continuous_const.mul (expCont.mul continuous_const)).mul continuous_const
  let V := fun t : ℝ => ∫ u in (0:ℝ)..1, LogResolvent.resolvent (X t) u * D t * LogResolvent.resolvent (X t) u
  have hlog (t : ℝ) : HasDerivAt (fun y => CFC.log (X y)) (V t) t :=
    LogResolvent.hasDerivAt_log_of_path X D derivX contD hpos t
  have hV (t : ℝ) : ‖V t Ω‖ ≤ ‖L Ω‖ := by
    dsimp only [V]; rw [hX t,hD t]
    exact norm_log_congruence_derivative_le τ Ω hτ (hm t) (hU t) hL
  have hpoint (t : ℝ) : HasDerivAt (fun y => CFC.log (X y) Ω) (V t Ω) t :=
    (((ContinuousLinearMap.apply ℂ H) Ω).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hlog t)
  have hend := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hpoint t).hasDerivWithinAt) (fun t _ => hV t)
  simpa only [X, one_smul, zero_smul, exp_zero, mul_one] using hend

/-- Logarithmic singular-value vectors of powers have stationary upper bounds
on their increments. This is the operator estimate required by the Hilbert-space
drift theorem. -/
theorem norm_logGram_pow_add_sub_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {S : H →L[ℂ] H} (hS : S ∈ M) (hU : IsUnit S) (n m : ℕ) :
    ‖(CFC.log (star (S^(n+m)) * S^(n+m))) Ω - (CFC.log (star (S^n) * S^n)) Ω‖ ≤
      ‖(CFC.log (star (S^m) * S^m)) Ω‖ := by
  let G := star (S^m) * S^m
  have hpos : IsStrictlyPositive G := ⟨star_mul_self_nonneg _, (hU.pow m).star.mul (hU.pow m)⟩
  have hm : G ∈ M := M.mul_mem (M.toStarSubalgebra.star_mem' (M.pow_mem hS m)) (M.pow_mem hS m)
  have hl : CFC.log G ∈ M := cfc_mem (𝕜' := ℂ) Real.log hm
  have hs : IsSelfAdjoint (CFC.log G) := by cfc_tac
  have hp := norm_log_congruence_sub_le τ Ω hτ (M.pow_mem hS n) (hU.pow n) hl hs
  rw [CFC.exp_log G hpos] at hp
  have he : star (S^(n+m)) * S^(n+m) = star (S^n) * G * S^n := by
    rw [Nat.add_comm, pow_add, star_mul]; simp only [G, mul_assoc]
  rw [he]; exact hp

end HaagerupSchultz

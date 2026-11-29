import HaagerupSchultz.DiskDimensionMetric
import HaagerupSchultz.LogResolvent
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! The affine positive-cone geodesic `A* exp(tL) A` supplies the logarithmic
displacement estimate in a tracial Hilbert space. -/

open MeasureTheory Filter OAI.Invariant233 NormedSpace
open scoped Topology InnerProductSpace HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private theorem real_smul_mem {A : H →L[ℂ] H} (ha : A ∈ M) (t : ℝ) : t • A ∈ M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact M.toStarSubalgebra.smul_mem ha _

omit [CompleteSpace H] in
private theorem commute_inverse {a b : H →L[ℂ] H} (h : Commute a b) (hb : IsUnit b) :
    Commute a (Ring.inverse b) := by
  obtain ⟨v,rfl⟩ := hb
  rw [Ring.inverse_unit]
  exact h.units_inv_right

private theorem inverse_mem {a : H →L[ℂ] H} (h : a ∈ M) (hu : IsUnit a) : Ring.inverse a ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  exact (commute_inverse (VonNeumannAlgebra.mem_commutant_iff.mp hb a h).symm hu).eq

private theorem gram_strict {a : H →L[ℂ] H} (ha : IsUnit a) :
    IsStrictlyPositive (star a * a) := ⟨star_mul_self_nonneg _, ha.star.mul ha⟩

/-- Tracial norm bound for the logarithmic derivative in a congruence direction.
The resolvent normalizing integral is the scalar functional-calculus identity
`∫₀¹ [1+t(X-1)]⁻² dt = X⁻¹`. -/
theorem norm_log_congruence_derivative_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {C Y : H →L[ℂ] H} (hC : C ∈ M) (hCU : IsUnit C) (hY : Y ∈ M)
    :
    ‖(∫ t in (0:ℝ)..1, Ring.inverse (1+t•(star C*C-1)) * (star C*Y*C) *
      Ring.inverse (1+t•(star C*C-1))) Ω‖ ≤ ‖Y Ω‖ := by
  let X := star C*C
  let R := LogResolvent.resolvent X
  let K := fun t => C * R t
  have hX : IsSelfAdjoint X := (star_mul_self_nonneg C).isSelfAdjoint
  have hXm : X ∈ M := M.mul_mem (M.toStarSubalgebra.star_mem' hC) hC
  have hR (t : ℝ) : star (R t) = R t :=
    (show IsSelfAdjoint (1 + t • (X - 1)) by
      simp [IsSelfAdjoint, star_add, star_smul, star_sub, hX.star_eq]).ringInverse.star_eq
  have hunit (t : ℝ) (ht : t ∈ Set.Icc 0 1) : IsUnit (1 + t • (X - 1)) :=
    LogResolvent.isUnit_segment X (gram_strict hCU) ht
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Commute X (R t) :=
    commute_inverse ((Commute.one_right X).add_right (((Commute.refl X).sub_right (Commute.one_right X)).smul_right t)) (hunit t ht)
  have hm (t : ℝ) (ht : t ∈ Set.Icc 0 1) : K t ∈ M :=
    M.mul_mem hC (inverse_mem (M.add_mem M.one_mem (real_smul_mem (M.sub_mem hXm M.one_mem) t)) (hunit t ht))
  have hcR : ContinuousOn R (Set.Icc 0 1) := LogResolvent.continuousOn_resolvent X (gram_strict hCU)
  have hR2 : IntervalIntegrable (fun t => (R t)^2) volume 0 1 :=
    (hcR.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnorm' : (∫ t in (0:ℝ)..1, (R t)^2) = Ring.inverse X := LogResolvent.integral_resolvent_sq X (gram_strict hCU)
  have h₁ : (∫ t in (0:ℝ)..1, star (K t) * K t) = 1 := by
    calc
      _ = ∫ t in (0:ℝ)..1, X * (R t)^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        dsimp only [K]
        rw [star_mul, hR]
        calc
          R t * star C * (C * R t) = (R t * X) * R t := by simp only [X, mul_assoc]
          _ = X * (R t)^2 := by rw [← (hp t ht).eq, mul_assoc, sq]
      _ = X * Ring.inverse X := by
        have h := (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) X).intervalIntegral_comp_comm hR2
        exact h.trans (congrArg (X * ·) hnorm')
      _ = 1 := Ring.mul_inverse_cancel X (gram_strict hCU).isUnit
  have h₂ : (∫ t in (0:ℝ)..1, K t * star (K t)) = 1 := by
    calc
      _ = ∫ t in (0:ℝ)..1, C * (R t)^2 * star C := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [K, star_mul, hR, sq, mul_assoc]
      _ = C * Ring.inverse X * star C := by
        have h := (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) C (star C)).intervalIntegral_comp_comm hR2
        exact h.trans (congrArg (fun Z => C*Z*star C) hnorm')
      _ = 1 := by
        obtain ⟨u,hu⟩ := hCU
        have he : X = ↑(star u * u) := by simp only [X,← hu, Units.val_mul, Units.coe_star]
        rw [he, Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← hu, ← mul_assoc, Units.mul_inv,
          one_mul, ← Units.coe_star, Units.inv_mul]
  have hres := norm_integral_kraus_le τ Ω hτ hY K (continuousOn_const.mul hcR) hm h₁ h₂
  convert hres using 1
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  simp only [K, star_mul, hR, mul_assoc]
  rfl

end HaagerupSchultz

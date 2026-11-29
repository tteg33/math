import BishopOperators.BishopApproxSimilarityLog
import HaagerupSchultz.LogPowerLimit
import HaagerupSchultz.LogPowerSupport

/-! Uniform logarithmic bounds for exterior translates of contractions. -/

open Filter HaagerupSchultz
open scoped Topology

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

theorem exterior_sub_isUnit {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (z : ℂ) (hz : 1 < ‖z‖) :
    IsUnit (A - z • (1 : H →L[ℂ] H)) := by
  have h : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) :=
    spectrum.mem_resolventSet_of_norm_lt (hA.trans_lt hz)
  simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using h.neg

/-- The uniform bound is independent of the contraction. -/
theorem norm_logPower_exterior_sub {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (z : ℂ) (hz : 1 < ‖z‖)
    (n : ℕ) : ‖normalizedLogPower (A - z • (1 : H →L[ℂ] H)) n‖ ≤
      Real.log (max 1 (max (‖z‖ + 1) (‖z‖ - 1)⁻¹)) := by
  let u := (exterior_sub_isUnit hA z hz).unit
  have hu : (u : H →L[ℂ] H) = A - z • (1 : H →L[ℂ] H) := rfl
  have hf : ‖(u : H →L[ℂ] H)‖ ≤ ‖z‖ + 1 := by
    rw [hu, norm_sub_rev]
    exact (norm_sub_le _ _).trans (add_le_add (by simp [norm_smul]) hA)
  have hi : ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ (‖z‖-1)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hz.le))
    intro y
    let x := (↑u⁻¹ : H →L[ℂ] H) y
    have hx : (u : H →L[ℂ] H) x = y := by
      change ((u : H →L[ℂ] H) * (↑u⁻¹ : H →L[ℂ] H)) y = y
      rw [Units.mul_inv]; rfl
    have hl := norm_sub_norm_le (z • x) (A x)
    rw [norm_smul, norm_sub_rev] at hl
    have hA' := A.le_of_opNorm_le hA x
    have hy : ‖A x - z • x‖ = ‖y‖ := congrArg norm hx
    rw [hy] at hl
    change ‖x‖ ≤ _
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hz)]
    nlinarith
  apply (norm_normalizedLogPower_le u n).trans
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max le_rfl (max_le_max hf hi))

theorem logPower_one_translate_tendsto {P : ℕ → H →L[ℂ] H} {N : H →L[ℂ] H}
    (hp : ∀ j, ‖P j‖ ≤ 1) (hn : ‖N‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun j => P j x) atTop (𝓝 (N x)))
    (hs : ∀ x, Tendsto (fun j => star (P j) x) atTop (𝓝 (star N x)))
    (z : ℂ) (hz : 1 < ‖z‖) (x : H) :
    Tendsto (fun j => normalizedLogPower (P j - z • 1) 1 x) atTop
      (𝓝 (normalizedLogPower (N - z • 1) 1 x)) := by
  have eqneg (X : H →L[ℂ] H) : X - z • 1 = -(z • 1 - X) := (neg_sub _ _).symm
  simp only [eqneg (P _), eqneg N, normalizedLogPower_neg, normalizedLogPower_one_apply]
  exact (logGram_translate_tendsto_of_contractions hp hn ht hs z hz x).const_smul ((2:ℝ)⁻¹)

end BishopOperators

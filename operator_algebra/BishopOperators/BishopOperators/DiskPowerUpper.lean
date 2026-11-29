import BishopOperators.Upstream.RegularizedLog
import HaagerupSchultz.NormalizedLogPower
import HaagerupSchultz.SpectralTrace
import OAI.Analysis.IrrationalRotation.Spectral.InvertibleDeterminant
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! A subexponential bound for the determinant of one plus an invertible power
when the normalized log singular values converge to zero on the trace vector. -/

noncomputable section

open Filter Set MeasureTheory OAI.Invariant233 HaagerupSchultz
open scoped Topology ENNReal CStarAlgebra HaagerupSchultz

namespace BishopOperators

private theorem scalar_log_one_add_le {x : ℝ} (hx : 0 < x) :
    Real.log (1+x) ≤ Real.log 2 + ‖Real.log x‖ := by
  rcases le_total x 1 with h | h
  · calc
      _ ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _)
  · calc
      _ ≤ Real.log (2*x) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
      _ ≤ _ := add_le_add_right (le_abs_self (Real.log x)) (Real.log 2)

private theorem log_one_add_le_log_two_add_abs {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {G : A} (hG : IsStrictlyPositive G) :
    CFC.log (1 + G) ≤ algebraMap ℝ A (Real.log 2) + CFC.abs (CFC.log G) := by
  have hlog : ContinuousOn Real.log (spectrum ℝ G) :=
    Real.continuousOn_log.mono (fun _ hx => (hG.spectrum_pos hx).ne')
  have hplus : ContinuousOn Real.log ((fun x : ℝ => 1+x) '' spectrum ℝ G) := by
    apply Real.continuousOn_log.mono
    rintro _ ⟨x, hx, rfl⟩
    exact ne_of_gt (by linarith [hG.spectrum_pos hx] : 0 < 1+x)
  have hsum : cfc (fun x : ℝ => 1+x) G = 1+G := by
    rw [cfc_const_add 1 (fun x : ℝ => x) G (by fun_prop) hG.isSelfAdjoint,
      cfc_id' ℝ G hG.isSelfAdjoint, map_one]
  calc
    _ = cfc (fun x : ℝ => Real.log (1+x)) G := by
      rw [cfc_comp' Real.log (fun x : ℝ => 1+x) G hplus (by fun_prop) hG.isSelfAdjoint, hsum]
      rfl
    _ ≤ cfc (fun x : ℝ => Real.log 2 + ‖Real.log x‖) G := by
      exact cfc_mono (fun _ hx => scalar_log_one_add_le (hG.spectrum_pos hx))
        (hplus.comp (by fun_prop) (mapsTo_image _ _)) (continuousOn_const.add hlog.norm)
    _ = _ := by
      rw [cfc_const_add _ _ G hlog.norm hG.isSelfAdjoint,
        cfc_comp' (fun x : ℝ => ‖x‖) Real.log G (by fun_prop) hlog hG.isSelfAdjoint,
        CFC.abs_eq_cfc_norm _ IsSelfAdjoint.log]
      rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem gram_one_add_bound (A : H →L[ℂ] H) :
    star (1+A) * (1+A) + 1 ≤ (3:ℝ) • (1 + star A * A) := by
  apply sub_nonneg.mp
  have hthree (X : H →L[ℂ] H) : (3:ℝ) • X = X+X+X := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
  have he : (3:ℝ) • (1 + star A * A) - (star (1+A) * (1+A) + 1) =
      star (1-A) * (1-A) + star A * A := by
    rw [hthree, star_add, star_sub, star_one]
    noncomm_ring
  exact he ▸ add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

private theorem norm_cfcAbs_apply (A : H →L[ℂ] H) (x : H) : ‖CFC.abs A x‖ = ‖A x‖ := by
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left]
  change Real.sqrt ((inner ℂ ((star (CFC.abs A) * CFC.abs A) x) x).re) =
    Real.sqrt ((inner ℂ ((star A * A) x) x).re)
  rw [(CFC.abs_nonneg A).isSelfAdjoint.star_eq, CFC.abs_mul_abs]

private theorem regularized_power_vector_bound (A : H →L[ℂ] H) (hA : IsUnit A)
    (Ω : H) (hΩ : ‖Ω‖ = 1) :
    (vectorTrace Ω (CFC.log (star (1+A) * (1+A) + 1))).re ≤
      2 * Real.log 3 + ‖CFC.log (star A*A) Ω‖ := by
  let G := star A * A
  have hG : IsStrictlyPositive G := ⟨star_mul_self_nonneg _, hA.star.mul hA⟩
  have hp : IsStrictlyPositive (star (1+A) * (1+A) + 1) :=
    IsStrictlyPositive.nonneg_add (star_mul_self_nonneg _) isStrictlyPositive_one
  have h3 : IsStrictlyPositive (1+G) := isStrictlyPositive_one.add_nonneg hG.nonneg
  have h := CFC.log_le_log (gram_one_add_bound A) hp
  change CFC.log _ ≤ CFC.log ((3:ℝ) • (1+G)) at h
  rw [CFC.log_smul' _ (by norm_num) h3] at h
  have he := vectorTrace_re_mono Ω (h.trans (add_le_add_right (log_one_add_le_log_two_add_abs hG) _))
  have hv (t : ℝ) : vectorTrace Ω (algebraMap ℝ (H →L[ℂ] H) t) = (t:ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    change inner ℂ Ω (t • Ω) = _
    rw [← IsScalarTower.algebraMap_smul ℂ t Ω, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have ha : (vectorTrace Ω (CFC.abs (CFC.log G))).re ≤ ‖CFC.log G Ω‖ := by
    calc
      _ ≤ ‖Ω‖ * ‖CFC.abs (CFC.log G) Ω‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ = _ := by rw [hΩ, one_mul, norm_cfcAbs_apply]
  have hvec (X Y : H →L[ℂ] H) : vectorTrace Ω (X+Y) = vectorTrace Ω X + vectorTrace Ω Y :=
    inner_add_right _ _ _
  simp only [hvec, hv, Complex.add_re, Complex.ofReal_re] at he
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  dsimp [G] at ha
  linarith

/-- Finite power bound on the normalized trace determinant. Singularities of
one plus the power cause no exception, since its determinant is an infimum. -/
theorem determinant_one_add_pow_le {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hτ : ∀ X : M, τ X = inner ℂ Ω ((X : H →L[ℂ] H) Ω))
    (B : M) (hB : IsUnit (B : H →L[ℂ] H)) {n : ℕ} (hn : n ≠ 0) :
    fugledeKadisonDeterminant τ (1 + B^n) ≤ ENNReal.ofReal
      (Real.exp (Real.log 3 + (n:ℝ) * ‖normalizedLogPower (B : H →L[ℂ] H) n Ω‖)) := by
  let b := (B : H →L[ℂ] H)
  let e := M.toStarSubalgebra.subtype
  have hmap := Upstream.regularizedLog_map e (1+B^n) 1 (by norm_num)
  have htrace : τ (CFC.log (star (1+B^n) * (1+B^n) + (1:ℝ) • (1:M))) =
      vectorTrace Ω (CFC.log (star (1+b^n) * (1+b^n) + 1)) := by
    rw [hτ]
    change vectorTrace Ω (e _) = _
    rw [hmap, one_smul]
    rfl
  have hscale : ‖CFC.log (star (b^n) * b^n) Ω‖ =
      (2*(n:ℝ)) * ‖normalizedLogPower b n Ω‖ := by
    have hn' : 0 < 2*(n:ℝ) := by positivity
    rw [normalizedLogPower, smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn'), ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  refine (iInf_le _ (⟨1, by norm_num⟩ : {r : ℝ // 0 < r})).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change (τ _).re / 2 ≤ _
  rw [htrace]
  have hh := regularized_power_vector_bound (b^n) (hB.pow n) Ω hΩ
  rw [hscale] at hh
  dsimp [b] at hh
  linarith

/-- Zero logarithmic drift at the trace vector rules out every fixed positive
exponential lower growth rate for the one-plus-power determinants. -/
theorem eventually_determinant_one_add_pow_le {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hτ : ∀ X : M, τ X = inner ℂ Ω ((X : H →L[ℂ] H) Ω))
    (B : M) (hB : IsUnit (B : H →L[ℂ] H))
    (hL : Tendsto (fun n : ℕ => normalizedLogPower (B : H →L[ℂ] H) n Ω) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, fugledeKadisonDeterminant τ (1+B^n) ≤
      ENNReal.ofReal (Real.exp ((n:ℝ)*δ)) := by
  have hnorm : Tendsto (fun n : ℕ => ‖normalizedLogPower (B : H →L[ℂ] H) n Ω‖)
      atTop (𝓝 0) := by simpa using hL.norm
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * Real.log 3 / δ)
  have hk' := (div_le_iff₀ hδ).mp hk
  filter_upwards [hnorm.eventually_lt_const (half_pos hδ), eventually_ge_atTop k,
    eventually_gt_atTop (0 : ℕ)] with n hx hkn hn
  apply (determinant_one_add_pow_le τ Ω hΩ hτ B hB hn.ne').trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hn' : 2*Real.log 3 ≤ (n:ℝ)*δ :=
    hk'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hδ.le)
  nlinarith [mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg (α := ℝ) n)]

end BishopOperators

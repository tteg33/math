import BishopOperators.DiskPowerUpper
import HaagerupSchultz.DiskDimensionCutoff
import HaagerupSchultz.LogPowerLimit

/-!
# An arbitrary-threshold determinant bound on powers

The positive part of the normalized log singular values controls every
phase of the translated power determinant. Unlike a bound using the norm
of the logarithm, this retains the distribution above each threshold.
-/

noncomputable section

open Filter Set MeasureTheory OAI.Invariant233 HaagerupSchultz
open scoped Topology ENNReal CStarAlgebra HaagerupSchultz

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem gram_one_add_regularization_le (A : H →L[ℂ] H) :
    star (1+A) * (1+A) + 1 ≤ (3:ℝ) • (1 + star A * A) := by
  apply sub_nonneg.mp
  have hthree (X : H →L[ℂ] H) : (3:ℝ) • X = X+X+X := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
  have he : (3:ℝ) • (1 + star A * A) - (star (1+A) * (1+A) + 1) =
      star (1-A) * (1-A) + star A * A := by
    rw [hthree, star_add, star_sub, star_one]
    noncomm_ring
  exact he ▸ add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

private theorem scalar_log_one_add_exp_le (q t x : ℝ) (hq : 0 ≤ q) :
    Real.log (1 + Real.exp (q * (x-t))) ≤ Real.log 2 + q * max (x-t) 0 := by
  have h₁ : 1 ≤ Real.exp (q * max (x-t) 0) :=
    Real.one_le_exp (mul_nonneg hq (le_max_right _ _))
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left (x-t) 0) hq)
  calc
    _ ≤ Real.log (2 * Real.exp (q * max (x-t) 0)) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

private theorem scaled_gram_eq_cfc (S : H →L[ℂ] H) (hu : IsUnit S) {n : ℕ}
    (hn : 0 < n) (t : ℝ) (c : ℂ) (hc : ‖c‖ = Real.exp (-(n : ℝ)*t)) :
    star (c • S^n) * (c • S^n) =
      cfc (fun x : ℝ => Real.exp ((2*(n : ℝ))*(x-t))) (normalizedLogPower S n) := by
  let L := normalizedLogPower S n
  let q : ℝ := 2*n
  have hL : IsSelfAdjoint L := normalizedLogPower_selfAdjoint S n
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : q • L = CFC.log (star (S^n) * S^n) := by
    change q • (q⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  have he : cfc (fun x : ℝ => Real.exp (q*x)) L = star (S^n) * S^n := by
    rw [cfc_comp_const_mul q Real.exp L Real.continuous_exp.continuousOn hL, hs,
      CFC.real_exp_eq_normedSpace_exp, CFC.exp_log _ ⟨star_mul_self_nonneg _, (hu.pow n).star.mul (hu.pow n)⟩]
  have hx : (fun x : ℝ => Real.exp (q*(x-t))) = (fun x : ℝ => ‖c‖^2 * Real.exp (q*x)) := by
    funext x
    rw [hc, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [q]
    ring
  change _ = cfc (fun x : ℝ => Real.exp (q*(x-t))) L
  rw [hx]
  change _ = cfc (fun x : ℝ => (‖c‖^2) • Real.exp (q*x)) L
  rw [cfc_smul (‖c‖^2) (fun x : ℝ => Real.exp (q*x)) L (by fun_prop), he, star_smul, smul_mul_smul]
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.coe_smul]

private theorem log_regularization_stopLoss (S : H →L[ℂ] H) (hu : IsUnit S) {n : ℕ}
    (hn : 0 < n) (t : ℝ) (c : ℂ) (hc : ‖c‖ = Real.exp (-(n : ℝ)*t)) :
    CFC.log (star (1+c•S^n) * (1+c•S^n) + 1) ≤
      algebraMap ℝ (H →L[ℂ] H) (Real.log 3) + algebraMap ℝ (H →L[ℂ] H) (Real.log 2) +
        (2*(n : ℝ)) • cfc (fun x : ℝ => max (x-t) 0) (normalizedLogPower S n) := by
  let B := c • S^n
  let L := normalizedLogPower S n
  let q : ℝ := 2*n
  have hL : IsSelfAdjoint L := normalizedLogPower_selfAdjoint S n
  have hP : IsStrictlyPositive (1 + star B * B) :=
    isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg _)
  have hQ : IsStrictlyPositive (star (1+B) * (1+B) + 1) :=
    IsStrictlyPositive.nonneg_add (star_mul_self_nonneg _) isStrictlyPositive_one
  have h := CFC.log_le_log (gram_one_add_regularization_le B) hQ
  rw [CFC.log_smul' _ (by norm_num) hP] at h
  apply h.trans
  rw [add_assoc]
  apply add_le_add le_rfl
  have he : 1 + star B * B =
      cfc (fun x : ℝ => 1 + Real.exp (q*(x-t))) L := by
    rw [cfc_const_add 1 (fun x : ℝ => Real.exp (q*(x-t))) L (by fun_prop) hL, map_one]
    exact congrArg (1 + ·) (scaled_gram_eq_cfc S hu hn t c hc)
  have hlog : ContinuousOn Real.log ((fun x : ℝ => 1 + Real.exp (q*(x-t))) '' spectrum ℝ L) := by
    apply Real.continuousOn_log.mono
    rintro _ ⟨x, _, rfl⟩
    exact ne_of_gt (by positivity)
  rw [he]
  change cfc Real.log (cfc (fun x : ℝ => 1 + Real.exp (q*(x-t))) L) ≤ _
  rw [← cfc_comp' Real.log (fun x : ℝ => 1 + Real.exp (q*(x-t))) L hlog (by fun_prop) hL]
  calc
    _ ≤ cfc (fun x : ℝ => Real.log 2 + q * max (x-t) 0) L :=
      cfc_mono (fun x _ => scalar_log_one_add_exp_le q t x (by dsimp [q]; positivity))
        (hlog.comp (by fun_prop) (mapsTo_image _ _)) (by fun_prop)
    _ = _ := by
      rw [cfc_const_add _ _ L (by fun_prop) hL]
      congr 1
      exact cfc_smul q (fun x : ℝ => max (x-t) 0) L (by fun_prop)

/-- The normalized determinant estimate for every threshold and every phase
of a scaled power. The error `log 3` is independent of the operator, threshold,
phase, and power. -/
theorem determinant_one_add_scaled_pow_stopLoss_le {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hτ : ∀ X : M, τ X = inner ℂ Ω ((X : H →L[ℂ] H) Ω))
    (S : M) (hu : IsUnit (S : H →L[ℂ] H)) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (c : ℂ) (hc : ‖c‖ = Real.exp (-(n : ℝ)*t)) :
    fugledeKadisonDeterminant τ (1 + c • S^n) ≤ ENNReal.ofReal
      (Real.exp (Real.log 3 + (n : ℝ) * (vectorTrace Ω
        (cfc (fun x : ℝ => max (x-t) 0) (normalizedLogPower (S : H →L[ℂ] H) n))).re)) := by
  let b := (S : H →L[ℂ] H)
  let e := M.toStarSubalgebra.subtype
  have hmap := Upstream.regularizedLog_map e (1+c•S^n) 1 (by norm_num)
  have htrace : τ (CFC.log (star (1+c•S^n) * (1+c•S^n) + (1:ℝ) • (1:M))) =
      vectorTrace Ω (CFC.log (star (1+c•b^n) * (1+c•b^n) + 1)) := by
    rw [hτ]
    change vectorTrace Ω (e _) = _
    rw [hmap, one_smul]
    rfl
  have h := vectorTrace_re_mono Ω (log_regularization_stopLoss b hu hn t c hc)
  have ha (X Y : H →L[ℂ] H) : vectorTrace Ω (X+Y) = vectorTrace Ω X + vectorTrace Ω Y :=
    inner_add_right _ _ _
  have hs (k : ℝ) (X : H →L[ℂ] H) : (vectorTrace Ω (k • X)).re = k * (vectorTrace Ω X).re := by
    change (inner ℂ Ω (k • X Ω)).re = _
    rw [← IsScalarTower.algebraMap_smul ℂ k (X Ω), inner_smul_right]
    simp [vectorTrace]
  have hv (k : ℝ) : vectorTrace Ω (algebraMap ℝ (H →L[ℂ] H) k) = (k : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    change inner ℂ Ω (k • Ω) = _
    rw [← IsScalarTower.algebraMap_smul ℂ k Ω, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  simp only [ha, hv, Complex.add_re, Complex.ofReal_re, hs] at h
  refine (iInf_le _ (⟨1, by norm_num⟩ : {r : ℝ // 0 < r})).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change (τ _).re / 2 ≤ _
  rw [htrace]
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  dsimp [b] at h ⊢
  linarith

/-- Strong convergence and the uniform norm bound for normalized log powers
imply convergence of all the positive-part traces. -/
theorem normalizedLog_stopLoss_tendsto (S L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (Ω : H) (t : ℝ) :
    Tendsto (fun n => (vectorTrace Ω (cfc (fun x : ℝ => max (x-t) 0)
      (normalizedLogPower S n))).re) atTop (𝓝 (vectorTrace Ω (cfc (fun x : ℝ => max (x-t) 0) L)).re) := by
  rcases subsingleton_or_nontrivial H with hsub | hnon
  · have hΩ : Ω = 0 := Subsingleton.elim _ _
    subst Ω
    simp [vectorTrace]
  let R := max C ‖L‖
  let K := Icc (-R) R
  have hspec (A : H →L[ℂ] H) (hA : ‖A‖ ≤ R) : spectrum ℝ A ⊆ K := by
    intro x hx
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem hx).trans hA)
  let f (x : ℝ) := max (x-t) 0
  have hf : Continuous f := by dsimp [f]; fun_prop
  let F : C(K, ℝ) := ⟨fun w => f w, hf.comp continuous_subtype_val⟩
  have hhom {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hb : spectrum ℝ A ⊆ K) :
      cfcHomSuperset ha hb F = cfc f A := by
    rw [cfcHomSuperset_apply, cfc_apply f A ha hf.continuousOn]
    rfl
  have h := cfc_strong_tendsto_on (normalizedLogPower_selfAdjoint S) hL hconv isCompact_Icc
    (fun n => hspec _ ((hC n).trans (le_max_left _ _))) (hspec _ (le_max_right _ _)) F Ω
  simp only [hhom] at h
  exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner h)

 /-- A phase realizing any exponential lower bound yields a stop-loss
 inequality for the limiting normalized logarithm. -/
theorem stopLoss_le_of_phase_determinant_lower {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hτ : ∀ X : M, τ X = inner ℂ Ω ((X : H →L[ℂ] H) Ω))
    (S : M) (hu : IsUnit (S : H →L[ℂ] H)) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower (S : H →L[ℂ] H) n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower (S : H →L[ℂ] H) n‖ ≤ C)
    (t m : ℝ)
    (hlow : ∀ n : ℕ, 0 < n → ∃ c : ℂ, ‖c‖ = Real.exp (-(n : ℝ)*t) ∧
      ENNReal.ofReal (Real.exp ((n : ℝ)*m)) ≤ fugledeKadisonDeterminant τ (1+c•S^n)) :
    m ≤ (vectorTrace Ω (cfc (fun x : ℝ => max (x-t) 0) L)).re := by
  let v (n : ℕ) := (vectorTrace Ω (cfc (fun x : ℝ => max (x-t) 0)
    (normalizedLogPower (S : H →L[ℂ] H) n))).re
  let w := (vectorTrace Ω (cfc (fun x : ℝ => max (x-t) 0) L)).re
  have hv : Tendsto v atTop (𝓝 w) := normalizedLog_stopLoss_tendsto _ _ hL hconv hC Ω t
  have herr := tendsto_const_div_atTop_nhds_zero_nat (Real.log 3)
  have hlim : Tendsto (fun n : ℕ => Real.log 3 / n + v n) atTop (𝓝 w) := by simpa using herr.add hv
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨c, hc, hc'⟩ := hlow n hn
  have hle := hc'.trans (determinant_one_add_scaled_pow_stopLoss_le τ Ω hΩ hτ S hu hn t c hc)
  have hreal : (n : ℝ)*m ≤ Real.log 3 + (n : ℝ)*v n :=
    Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_left₀ hnR).mp
  nlinarith [div_mul_cancel₀ (Real.log 3) hnR.ne']

end BishopOperators

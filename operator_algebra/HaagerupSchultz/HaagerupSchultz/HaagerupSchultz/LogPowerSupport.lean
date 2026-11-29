import HaagerupSchultz.LogPowerConvergence

/-! The limiting logarithmic velocity supports every finite-time displacement. -/

open Filter OAI.Invariant233
open scoped Topology InnerProductSpace HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

theorem normalizedLogPower_one_apply (S : H →L[ℂ] H) (x : H) :
    normalizedLogPower S 1 x = (2 : ℝ)⁻¹ • (CFC.log (star S * S)) x := by
  simp only [normalizedLogPower, Nat.cast_one, mul_one, pow_one, smul_apply]

/-- If the tracial logarithmic velocity exists then its distance to the
one-step logarithm is controlled by the difference of their squared norms. -/
theorem normalizedLogPower_one_dist_sq_le {S : H →L[ℂ] H} (hS : S ∈ M) (hU : IsUnit S)
    (Ω : H) (τ : TracialState M) (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω)) {v : H}
    (hv : Tendsto (fun n => normalizedLogPower S n Ω) atTop (𝓝 v)) :
    ‖normalizedLogPower S 1 Ω - v‖ ^ 2 ≤ ‖normalizedLogPower S 1 Ω‖ ^ 2 - ‖v‖ ^ 2 := by
  have hi := norm_logGram_pow_add_sub_le τ Ω hτ hS hU
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let x := fun n : ℕ => (2 : ℝ)⁻¹ • CFC.log (star (S^n)*S^n) Ω
  have he (n : ℕ) : (n : ℝ)⁻¹ • x n = normalizedLogPower S n Ω := by
    simp only [x, normalizedLogPower, smul_apply, smul_smul, mul_inv_rev]
  have hx : ∀ n k, ‖x (n+k) - x n‖ ≤ ‖x k‖ := by
    intro n k
    dsimp only [x]; rw [← smul_sub, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hi n k) (norm_nonneg _)
  have hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x n) atTop (𝓝 v) := by simpa only [he] using hv
  simpa only [he] using normalized_displacement_support x hx hy (k := 1) (by decide)

/-- If the one-step logarithms converge on the trace vector and their limiting
energy is attained by the asymptotic velocities, then those velocities converge
to the same vector. -/
theorem logarithmic_velocities_tendsto_on_vector (S : ℕ → H →L[ℂ] H) (v : ℕ → H)
    (hS : ∀ j, S j ∈ M) (hU : ∀ j, IsUnit (S j)) (Ω : H) (τ : TracialState M) (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    (hvel : ∀ j, Tendsto (fun n => normalizedLogPower (S j) n Ω) atTop (𝓝 (v j)))
    {w : H} (hstep : Tendsto (fun j => normalizedLogPower (S j) 1 Ω) atTop (𝓝 w))
    (henergy : Tendsto (fun j => ‖v j‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2))) :
    Tendsto v atTop (𝓝 w) := by
  let u := fun j => normalizedLogPower (S j) 1 Ω
  have hstep' : Tendsto u atTop (𝓝 w) := hstep
  have hgap : Tendsto (fun j => ‖u j‖ ^ 2 - ‖v j‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using (hstep'.norm.pow 2).sub henergy
  have hsq := squeeze_zero (fun j => sq_nonneg ‖u j - v j‖)
    (fun j => normalizedLogPower_one_dist_sq_le (hS j) (hU j) Ω τ hτ (hvel j)) hgap
  have hd : Tendsto (fun j => u j - v j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [sub_sub_cancel, sub_zero] using hstep'.sub hd

end HaagerupSchultz

import HaagerupSchultz.LogPowerConvergence

/-! The limiting tracial second moment of the logarithmic singular growth is
invariant under bounded similarity. Its square root is bounded by the
one-step logarithmic displacement of every similar operator. -/

noncomputable section

open Filter OAI.Invariant233
open scoped Topology HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Twice the tracial L² length of the logarithm of the singular values. -/
def logGramLength (Ω : H) (B : H →L[ℂ] H) : ℝ := ‖CFC.log (star B * B) Ω‖

/-- Subadditivity of logarithmic displacement under multiplication. -/
theorem logGramLength_mul_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {X Y : H →L[ℂ] H} (hX : X ∈ M) (hXu : IsUnit X) (hY : Y ∈ M) (hYu : IsUnit Y) :
    logGramLength Ω (X * Y) ≤ logGramLength Ω X + logGramLength Ω Y := by
  let G := star X * X
  have hg : G ∈ M := M.mul_mem (M.toStarSubalgebra.star_mem' hX) hX
  have hl : CFC.log G ∈ M := cfc_mem (𝕜' := ℂ) Real.log hg
  have hpos : IsStrictlyPositive G := ⟨star_mul_self_nonneg _, hXu.star.mul hXu⟩
  have hd := norm_log_congruence_sub_le τ Ω hτ hY hYu hl IsSelfAdjoint.log
  rw [CFC.exp_log G hpos] at hd
  have eqg : star (X * Y) * (X * Y) = star Y * G * Y := by simp [G, mul_assoc]
  unfold logGramLength
  rw [eqg]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hd le_rfl)

/-- Power growth of the length is at most linear in the exponent. -/
theorem logGramLength_pow_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {X : H →L[ℂ] H} (hX : X ∈ M) (hXu : IsUnit X) (n : ℕ) :
    logGramLength Ω (X ^ n) ≤ n * logGramLength Ω X := by
  induction n with
  | zero => simp [logGramLength]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (logGramLength_mul_le τ Ω hτ (M.pow_mem hX n) (hXu.pow n) hX hXu).trans
      (add_le_add ih le_rfl)

omit [CompleteSpace H] in
private theorem conjugate_pow (C B D : H →L[ℂ] H) (hCD : C * D = 1) (hDC : D * C = 1)
    (n : ℕ) : (C * B * D) ^ n = C * B ^ n * D := by
  induction n with
  | zero => simp [hCD]
  | succ n ih => rw [pow_succ, ih, pow_succ, mul_assoc (C * B ^ n), ← mul_assoc D, ← mul_assoc D, hDC]; simp [mul_assoc]

/-- Changing basis adds at most a constant independent of the power. -/
theorem logGramLength_similar_pow_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {B C D : H →L[ℂ] H} (hB : B ∈ M) (hU : IsUnit B) (hC : C ∈ M) (hD : D ∈ M)
    (hCD : C * D = 1) (hDC : D * C = 1) (n : ℕ) :
    logGramLength Ω ((C * B * D) ^ n) ≤
      logGramLength Ω (B ^ n) + (logGramLength Ω C + logGramLength Ω D) := by
  let u : (H →L[ℂ] H)ˣ := ⟨C, D, hCD, hDC⟩
  have hc : IsUnit C := u.isUnit
  have hd : IsUnit D := u⁻¹.isUnit
  rw [conjugate_pow C B D hCD hDC]
  calc
    _ ≤ logGramLength Ω (C * B ^ n) + logGramLength Ω D :=
      logGramLength_mul_le τ Ω hτ (M.mul_mem hC (M.pow_mem hB n))
        (hc.mul (hU.pow n)) hD hd
    _ ≤ (logGramLength Ω C + logGramLength Ω (B ^ n)) + logGramLength Ω D :=
      add_le_add (logGramLength_mul_le τ Ω hτ hC hc (M.pow_mem hB n) (hU.pow n)) le_rfl
    _ = _ := by ring

theorem norm_normalizedLogPower_apply (Ω : H) (B : H →L[ℂ] H) (n : ℕ) :
    ‖normalizedLogPower B n Ω‖ = logGramLength Ω (B ^ n) / (2 * n) := by
  simp only [normalizedLogPower, smul_apply, norm_smul, logGramLength, div_eq_mul_inv]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ))⁻¹), mul_comm]

/-- The norm of the vacuum drift is bounded by the one-step energy of every
bounded similarity. -/
theorem norm_drift_le_similar_oneStep (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {B C D : H →L[ℂ] H} (hB : B ∈ M) (hU : IsUnit B) (hC : C ∈ M) (hD : D ∈ M)
    (hCD : C * D = 1) (hDC : D * C = 1)
    {v : H} (hv : Tendsto (fun n => normalizedLogPower B n Ω) atTop (𝓝 v)) :
    ‖v‖ ≤ ‖normalizedLogPower (C * B * D) 1 Ω‖ := by
  let u : (H →L[ℂ] H)ˣ := ⟨C, D, hCD, hDC⟩
  let Y := C * B * D
  let K := (logGramLength Ω D + logGramLength Ω C) / 2
  have hY : Y ∈ M := M.mul_mem (M.mul_mem hC hB) hD
  have hYu : IsUnit Y := (u.isUnit.mul hU).mul u⁻¹.isUnit
  have hback : D * Y * C = B := by simp only [Y, mul_assoc, hDC, mul_one]; rw [← mul_assoc, hDC, one_mul]
  have upper (n : ℕ) (hn : 0 < n) :
      ‖normalizedLogPower B n Ω‖ ≤ K / n + ‖normalizedLogPower Y 1 Ω‖ := by
    have hb := logGramLength_similar_pow_le τ Ω hτ hY hYu hD hC hDC hCD n
    rw [hback] at hb
    have h := hb.trans (add_le_add (logGramLength_pow_le τ Ω hτ hY hYu n) le_rfl)
    rw [norm_normalizedLogPower_apply, norm_normalizedLogPower_apply]
    simp only [pow_one, Nat.cast_one, mul_one]
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := h
      _ = _ := by dsimp [K]; field_simp; ring
  have upperlim : Tendsto (fun n : ℕ => K / n + ‖normalizedLogPower Y 1 Ω‖) atTop
      (𝓝 ‖normalizedLogPower Y 1 Ω‖) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat K).add_const ‖normalizedLogPower Y 1 Ω‖
  exact le_of_tendsto_of_tendsto hv.norm upperlim
    ((eventually_gt_atTop 0).mono (fun n hn => upper n hn))

/-- Similarity preserves the limiting norm of the normalized log-singular-value
vector on the tracial vacuum, hence its limiting second moment. -/
theorem norm_drift_similar_eq (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {B C D : H →L[ℂ] H} (hB : B ∈ M) (hU : IsUnit B) (hC : C ∈ M) (hD : D ∈ M)
    (hCD : C * D = 1) (hDC : D * C = 1) {v w : H}
    (hv : Tendsto (fun n => normalizedLogPower B n Ω) atTop (𝓝 v))
    (hw : Tendsto (fun n => normalizedLogPower (C * B * D) n Ω) atTop (𝓝 w)) :
    ‖w‖ = ‖v‖ := by
  have bound {X P Q : H →L[ℂ] H} (hX : X ∈ M) (hXu : IsUnit X) (hP : P ∈ M)
      (hQ : Q ∈ M) (hPQ : P * Q = 1) (hQP : Q * P = 1) {x y : H}
      (hx : Tendsto (fun n => normalizedLogPower X n Ω) atTop (𝓝 x))
      (hy : Tendsto (fun n => normalizedLogPower (P * X * Q) n Ω) atTop (𝓝 y)) :
      ‖y‖ ≤ ‖x‖ := by
    let K := (logGramLength Ω P + logGramLength Ω Q) / 2
    have lim : Tendsto (fun n : ℕ => ‖normalizedLogPower X n Ω‖ + K / n) atTop (𝓝 ‖x‖) := by
      simpa using hx.norm.add (tendsto_const_div_atTop_nhds_zero_nat K)
    apply le_of_tendsto_of_tendsto hy.norm lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_normalizedLogPower_apply, norm_normalizedLogPower_apply]
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := logGramLength_similar_pow_le τ Ω hτ hX hXu hP hQ hPQ hQP n
      _ = _ := by dsimp [K]; field_simp
  refine le_antisymm (bound hB hU hC hD hCD hDC hv hw) ?_
  let u : (H →L[ℂ] H)ˣ := ⟨C, D, hCD, hDC⟩
  have hM := M.mul_mem (M.mul_mem hC hB) hD
  have hY : IsUnit (C * B * D) := (u.isUnit.mul hU).mul u⁻¹.isUnit
  have hback : D * (C * B * D) * C = B := by simp only [mul_assoc, hDC, mul_one]; rw [← mul_assoc, hDC, one_mul]
  exact bound hM hY hD hC hDC hCD hw (by rw [hback]; exact hv)

end HaagerupSchultz

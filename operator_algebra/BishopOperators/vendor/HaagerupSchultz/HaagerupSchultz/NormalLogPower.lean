import HaagerupSchultz.NormalizedLogPower

/-! On an invertible normal operator the logarithmic singular growth is
already reached after one power. -/

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem normalizedLogPower_normal_eq_one {S : H →L[ℂ] H} (hN : IsStarNormal S)
    (hU : IsUnit S) {n : ℕ} (hn : 0 < n) :
    normalizedLogPower S n = normalizedLogPower S 1 := by
  have hg : star (S ^ n) * S ^ n = (star S * S) ^ n := by
    rw [star_pow, hN.star_comm_self.mul_pow]
  have hne : ∀ t ∈ spectrum ℝ (star S * S), t ≠ 0 :=
    fun t ht h => spectrum.zero_notMem ℝ (hU.star.mul hU) (h ▸ ht)
  simp only [normalizedLogPower, hg, CFC.log_pow n _ hne, Nat.cast_one, mul_one, pow_one]
  rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul]
  congr 1
  have hp : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp

end HaagerupSchultz

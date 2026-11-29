import HaagerupSchultz.NormalizedLogPower
import HaagerupSchultz.HilbertDrift
import HaagerupSchultz.VacuumStrongLimit
import HaagerupSchultz.SpectralTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! Logarithms of powers of an invertible operator stay uniformly bounded after
normalization. A log-Gram increment inequality on a faithful tracial vector
then yields a self-adjoint strong limit inside its von Neumann algebra. -/

open Filter OAI.Invariant233
open scoped Topology HaagerupSchultz

noncomputable section

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem normalizedLogPower_mem {M : VonNeumannAlgebra H} {B : H →L[ℂ] H}
    (hB : B ∈ M) (n : ℕ) : normalizedLogPower B n ∈ M := by
  unfold normalizedLogPower
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  apply M.toStarSubalgebra.smul_mem
  exact cfc_mem (𝕜' := ℂ) (s := M) Real.log (mul_mem (star_mem (M.pow_mem hB n)) (M.pow_mem hB n))

variable [Nontrivial H]

/-- A single norm bound for every normalized logarithm. It only involves the
norms of the original operator and its inverse. -/
theorem norm_normalizedLogPower_le (u : (H →L[ℂ] H)ˣ) (n : ℕ) :
    ‖normalizedLogPower (u : H →L[ℂ] H) n‖ ≤
      Real.log (max 1 (max ‖(u : H →L[ℂ] H)‖ ‖(↑u⁻¹ : H →L[ℂ] H)‖)) := by
  let K := max 1 (max ‖(u : H →L[ℂ] H)‖ ‖(↑u⁻¹ : H →L[ℂ] H)‖)
  have hk : 1 ≤ K := le_max_left _ _
  have hkp : 0 < K := zero_lt_one.trans_le hk
  have hklog := Real.log_nonneg hk
  have hu : ‖(u : H →L[ℂ] H)‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hv : ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hn : n = 0
  · simpa [hn, normalizedLogPower, K] using hklog
  have h2n : 0 < 2 * (n : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  let v : (H →L[ℂ] H)ˣ := star (u^n) * u^n
  have hgram : (v : H →L[ℂ] H) = star ((u : H →L[ℂ] H)^n) * (u : H →L[ℂ] H)^n := rfl
  have hinv : (↑v⁻¹ : H →L[ℂ] H) =
      (↑u⁻¹ : H →L[ℂ] H)^n * star ((↑u⁻¹ : H →L[ℂ] H)^n) := rfl
  have hpow {A : H →L[ℂ] H} (hA : ‖A‖ ≤ K) : ‖A^n‖ ≤ K^n :=
    (norm_pow_le A n).trans (pow_le_pow_left₀ (norm_nonneg _) hA n)
  have hbound (t : ℝ) (ht : t ∈ spectrum ℝ (v : H →L[ℂ] H)) : ‖Real.log t‖ ≤ 2*n*Real.log K := by
    have hp : IsStrictlyPositive (v : H →L[ℂ] H) := ⟨hgram ▸ star_mul_self_nonneg _, v.isUnit⟩
    have ht0 := hp.spectrum_pos ht
    let ut : ℝˣ := Units.mk0 t ht0.ne'
    have htin : t⁻¹ ∈ spectrum ℝ (↑v⁻¹ : H →L[ℂ] H) := (spectrum.inv_mem_iff (r := ut) (a := v)).mp ht
    have hg : t ≤ (K^n)^2 := by
      calc
        t = ‖t‖ := (Real.norm_of_nonneg ht0.le).symm
        _ ≤ ‖(v : H →L[ℂ] H)‖ := spectrum.norm_le_norm_of_mem ht
        _ ≤ _ := by
          rw [hgram, sq]
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg (by simpa only [norm_star] using hpow hu) (hpow hu) (norm_nonneg _) (pow_nonneg hkp.le _))
    have hgi : t⁻¹ ≤ (K^n)^2 := by
      calc
        t⁻¹ = ‖t⁻¹‖ := (Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)).symm
        _ ≤ ‖(↑v⁻¹ : H →L[ℂ] H)‖ := spectrum.norm_le_norm_of_mem htin
        _ ≤ _ := by
          rw [hinv, sq]
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg (hpow hv) (by simpa only [norm_star] using hpow hv) (norm_nonneg _) (pow_nonneg hkp.le _))
    have hh := Real.log_le_log ht0 hg
    have hhi := Real.log_le_log (inv_pos.mpr ht0) hgi
    simp only [Real.log_pow, Nat.cast_ofNat, Real.log_inv] at hh hhi
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hlog : ‖CFC.log (v : H →L[ℂ] H)‖ ≤ 2*n*Real.log K :=
    norm_cfc_le (mul_nonneg h2n.le hklog) hbound
  change ‖(2 * (n:ℝ))⁻¹ • CFC.log (star ((u : H →L[ℂ] H)^n) * (u : H →L[ℂ] H)^n)‖ ≤ _
  rw [← hgram, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2n.le)]
  calc
    (2 * (n:ℝ))⁻¹ * ‖CFC.log (v : H →L[ℂ] H)‖ ≤ (2*(n:ℝ))⁻¹ * (2*n*Real.log K) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h2n.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ h2n.ne', one_mul]

/-- A subadditive displacement bound in the Hilbert norm on the tracial vacuum
is enough for strong convergence of the whole bounded operator sequence. -/
theorem exists_strongLimit_normalizedLogPower {M : VonNeumannAlgebra H} {B : H →L[ℂ] H}
    (hBM : B ∈ M) (hB : IsUnit B) (Ω : H) (hΩ : IsFaithfulTracialVector M Ω)
    (hinc : ∀ n k : ℕ,
      ‖CFC.log (star (B^(n+k))*B^(n+k)) Ω - CFC.log (star (B^n)*B^n) Ω‖ ≤
      ‖CFC.log (star (B^k)*B^k) Ω‖) :
    ∃ L : H →L[ℂ] H, L ∈ M ∧ IsSelfAdjoint L ∧
      (∀ x, Tendsto (fun n => normalizedLogPower B n x) atTop (𝓝 (L x))) ∧
      ∃ C : ℝ, ∀ n, ‖normalizedLogPower B n‖ ≤ C := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  obtain ⟨v, hv⟩ := normalized_displacement_tendsto
    (fun n : ℕ => CFC.log (star (B^n)*B^n) Ω) hinc
  have hlim : Tendsto (fun n => normalizedLogPower B n Ω) atTop (𝓝 ((2:ℝ)⁻¹ • v)) := by
    convert (hv.const_smul ((2:ℝ)⁻¹)) using 1
    funext n
    simp only [normalizedLogPower, smul_apply, smul_smul, mul_inv_rev]
    rw [mul_comm]
  have hb := fun n => norm_normalizedLogPower_le hB.unit n
  obtain ⟨L, hLM, hL⟩ := exists_strongLimit_of_vacuum_cauchy M Ω hΩ (normalizedLogPower B)
    (normalizedLogPower_mem hBM) hb hlim.cauchySeq
  exact ⟨L, hLM, isSelfAdjoint_of_strongLimit (normalizedLogPower_selfAdjoint B) hL, hL, _, hb⟩

end HaagerupSchultz

import HaagerupSchultz.NormalizedLogPower
import HaagerupSchultz.SpectralTrace
import OAI.Analysis.IrrationalRotation.Spectral.TracialInvertibleDeterminant

/-!
# A scalar limit of the normalized log powers vanishes

At determinant one, the trace of the logarithm of the squared modulus is zero.
For a vector trace, this gives a scalar matrix coefficient which vanishes at
every positive power. Its limit distinguishes scalar multiples of the identity.
-/

noncomputable section

open Filter MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal Topology HaagerupSchultz

namespace BishopOperators

theorem map_log_gram_of_unit {A E : Type*} [CStarAlgebra A] [CStarAlgebra E]
    (φ : A →⋆ₐ[ℂ] E) (hφ : Continuous φ) (a : A) (ha : IsUnit a) :
    φ (CFC.log (star a * a)) = CFC.log (star (φ a) * φ a) := by
  have hunit : IsUnit (star a * a) := ha.star.mul ha
  have hc : ContinuousOn Real.log (spectrum ℝ (star a * a)) := by
    apply Real.continuousOn_log.mono
    rintro x hx rfl
    exact spectrum.zero_notMem ℝ hunit hx
  have hs : IsSelfAdjoint (star a * a) := by simp [IsSelfAdjoint]
  have hφs : IsSelfAdjoint (φ (star a * a)) := by
    change star (φ _) = φ _
    rw [← map_star, hs.star_eq]
  rw [CFC.log, φ.map_cfc Real.log _ hc hφ hs hφs]
  simp only [map_mul, map_star, CFC.log]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

omit [CompleteSpace H] in
private theorem re_inner_real_smul (Ω v : H) (s : ℝ) :
    (inner ℂ Ω (s • v)).re = s * (inner ℂ Ω v).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  simp [Complex.mul_re]

/-- If a power has determinant one, its normalized logarithmic modulus has
zero real vacuum matrix coefficient. -/
theorem normalizedLogPower_vacuum_re_eq_zero (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω)) (B : M) (hB : IsUnit B)
    (n : ℕ) (hd : fugledeKadisonDeterminant τ (B ^ n) = 1) :
    (inner ℂ Ω (normalizedLogPower (B : H →L[ℂ] H) n Ω)).re = 0 := by
  let b := (B : H →L[ℂ] H)
  let a := B ^ n
  have ha : IsUnit a := hB.pow n
  have heq := fugledeKadisonDeterminant_of_isUnit τ a ha
  change fugledeKadisonDeterminant τ a = 1 at hd
  rw [heq] at hd
  have ht := congrArg ENNReal.toReal hd
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one,
    Real.exp_eq_one_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at ht
  let e := M.toStarSubalgebra.subtype
  have hm := map_log_gram_of_unit e continuous_subtype_val a ha
  have hgram : (τ (CFC.log (star a * a))).re =
      (inner ℂ Ω (CFC.log (star (b^n) * b^n) Ω)).re := by
    rw [hτ]
    change (inner ℂ Ω ((e _) Ω)).re = _
    rw [hm]
    rfl
  rw [normalizedLogPower, smul_apply, re_inner_real_smul]
  change (2 * (n : ℝ))⁻¹ * (inner ℂ Ω (CFC.log (star (b^n) * b^n) Ω)).re = 0
  rw [← hgram, ht, mul_zero]

/-- For an invertible element whose positive powers have determinant one, a
scalar vacuum limit of the normalized logarithmic moduli must vanish. -/
theorem normalizedLogPower_scalar_vacuum (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω)) (B : M) (hB : IsUnit B)
    (hdet : ∀ n : ℕ, 0 < n → fugledeKadisonDeterminant τ (B^n) = 1) {c : ℝ}
    (hlim : Tendsto (fun n : ℕ => normalizedLogPower (B : H →L[ℂ] H) n Ω) atTop (𝓝 (c • Ω))) :
    c = 0 ∧ Tendsto (fun n : ℕ => normalizedLogPower (B : H →L[ℂ] H) n Ω) atTop (𝓝 0) := by
  have hΩ : inner ℂ Ω Ω = 1 := by simpa using (hτ 1).symm.trans τ.map_one
  have hcoeff : Tendsto (fun n : ℕ => (inner ℂ Ω (normalizedLogPower (B : H →L[ℂ] H) n Ω)).re)
      atTop (𝓝 c) := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := Ω) |>.inner hlim)
    simpa only [Function.comp_def, re_inner_real_smul, hΩ, Complex.one_re, mul_one] using ht
  have hz : ∀ᶠ n : ℕ in atTop,
      (inner ℂ Ω (normalizedLogPower (B : H →L[ℂ] H) n Ω)).re = 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact normalizedLogPower_vacuum_re_eq_zero τ Ω hτ B hB n (hdet n hn)
  have hc := tendsto_nhds_unique hcoeff (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
  exact ⟨hc, by simpa [hc] using hlim⟩

end BishopOperators

import HaagerupSchultz.Radial

/-! Scaling an operator scales the exponential growth radius of its
approximating vectors. -/

noncomputable section
open Filter Asymptotics
open scoped NNReal Topology

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The approximating vectors themselves are unchanged by a nonzero rescaling. -/
theorem radialSubmodule_le_smul (T : H →L[ℂ] H) (r : ℝ≥0) {c : ℂ} (hc : c ≠ 0) :
    radialSubmodule T r ≤ radialSubmodule (c • T) (‖c‖₊ * r) := by
  rintro x ⟨u, hu, hrate⟩
  refine ⟨u, hu, fun s hs => ?_⟩
  have hp := norm_pos_iff.mpr hc
  have hsr : (r:ℝ) < s/‖c‖ := (lt_div_iff₀ hp).2 (by simpa [mul_comm] using hs)
  obtain ⟨K, hK⟩ := isBigO_iff.mp (hrate (s/‖c‖) hsr)
  have hs0 : 0 ≤ s := (‖c‖₊ * r).coe_nonneg.trans hs.le
  apply isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [hK] with n hn
  simp only [Real.norm_of_nonneg (pow_nonneg (div_nonneg hs0 hp.le) n)] at hn
  simp only [smul_pow, smul_apply, norm_smul, norm_pow, Real.norm_of_nonneg (pow_nonneg hs0 n)]
  calc
    _ ≤ ‖c‖^n*(K*(s/‖c‖)^n) := mul_le_mul_of_nonneg_left hn (pow_nonneg hp.le n)
    _ = K*s^n := by rw [div_pow]; field_simp

theorem radialSubmodule_smul (T : H →L[ℂ] H) (r : ℝ≥0) {c : ℂ} (hc : c ≠ 0) :
    radialSubmodule (c • T) (‖c‖₊ * r) = radialSubmodule T r := by
  apply le_antisymm _ (radialSubmodule_le_smul T r hc)
  have h := radialSubmodule_le_smul (c • T) (‖c‖₊ * r) (inv_ne_zero hc)
  simpa only [inv_smul_smul₀ hc, nnnorm_inv, ← mul_assoc,
    inv_mul_cancel₀ (nnnorm_ne_zero_iff.mpr hc), one_mul] using h

end HaagerupSchultz

import BishopOperators.BrownRotationHalfDisk

/-! The open upper semicircle has exactly one half of angular probability. -/

noncomputable section

open MeasureTheory HaagerupSchultz Filter Set
open scoped ENNReal

namespace BishopOperators

theorem angularProbability_upperHalfPlane (R : ℝ) (hR : 0 < R) :
    angularProbability R upperHalfPlane = 1/2 := by
  have hnot (y : ℂ) : ∀ᵐ w ∂angularProbability R, w ≠ y := by
    simpa [ae_iff] using angularProbability_singleton R hR.ne' y
  rw [← angularProbability_halfMassDisk R 2 hR (by norm_num)]
  apply measure_congr
  filter_upwards [angularProbability_sphere_ae R hR.le, hnot (R:ℂ), hnot (-(R:ℂ))] with w hw hp hm
  have hn := mem_sphere_zero_iff_norm.mp hw
  have hi : w.im ≠ 0 := by
    intro h
    have hn' : w.re*w.re+w.im*w.im = R^2 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hn]
    have hs : w.re^2 = R^2 := by nlinarith [h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h'
    · exact hp (Complex.ext (by simpa using h') (by simpa using h))
    · exact hm (Complex.ext (by simpa using h') (by simpa using h))
  apply propext
  rw [mem_halfMassDisk_iff (by norm_num : (0:ℝ)<2) hn]
  change 0 < w.im ↔ 0 ≤ w.im
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hi.symm⟩

end BishopOperators

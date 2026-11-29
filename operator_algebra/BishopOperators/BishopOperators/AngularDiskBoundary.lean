import BishopOperators.AngularHalfDisk

/-! Every circle with nonzero center is a continuity boundary for the uniform
measure on a circle about zero. The two possible intersection points are obtained
from the real and imaginary parts of w times the conjugate of the center. -/

noncomputable section

open Set MeasureTheory Real
open scoped ComplexConjugate

namespace BishopOperators

theorem angularProbability_exteriorSphere_null {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z ≠ 0) (r : ℝ) : angularProbability R (Metric.sphere z r) = 0 := by
  let b := (R^2+‖z‖^2-r^2)/2
  let v := √((R*‖z‖)^2 - b^2)
  let x : ℂ := ⟨b,v⟩ / conj z
  let y : ℂ := ⟨b,-v⟩ / conj z
  have hc : conj z ≠ 0 := by simpa only [ne_eq, map_eq_zero] using hz
  have hle : angularProbability R (Metric.sphere z r) ≤ angularProbability R ({x} ∪ {y}) := by
    apply measure_mono_ae
    filter_upwards [angularProbability_sphere_ae R hR.le] with w hw
    intro h
    have hn := mem_sphere_zero_iff_norm.mp hw
    have hr : ‖w-z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h
    have he := congrArg (fun s : ℝ => s^2) hr
    have hw2 := congrArg (fun s : ℝ => s^2) hn
    have hb : (w*conj z).re = b := by
      dsimp only [b]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im] at he hw2 ⊢
      nlinarith
    have hlen : ‖w*conj z‖ = R*‖z‖ := by rw [norm_mul, Complex.norm_conj,hn]
    have he2 := congrArg (fun s : ℝ => s^2) hlen
    simp only [Complex.sq_norm, Complex.normSq_apply, hb] at he2
    have hv : v^2 = (w*conj z).im^2 := by
      dsimp only [v]
      have h' : (R*‖z‖)^2-b^2 = (w*conj z).im^2 := by nlinarith
      rw [h',sq_sqrt (sq_nonneg _)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv.symm with h' | h'
    · exact Or.inl ((eq_div_iff hc).2 (Complex.ext hb h'))
    · exact Or.inr ((eq_div_iff hc).2 (Complex.ext hb h'))
  exact le_zero_iff.mp (hle.trans_eq (measure_union_null (angularProbability_singleton R hR.ne' _)
    (angularProbability_singleton R hR.ne' _)))

end BishopOperators

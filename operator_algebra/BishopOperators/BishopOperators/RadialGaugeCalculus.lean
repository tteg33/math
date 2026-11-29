import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A rotationally covariant complex gradient with nonnegative antiholomorphic
derivative gives a nondecreasing radial potential. -/

noncomputable section

namespace BishopOperators.Radial

open Set Complex

private theorem angular_gradient_identity (G C D : ℂ → ℂ)
    (hd : ∀ (b : ℝ → ℂ) (t : ℝ) (d : ℂ), HasDerivAt b d t →
      HasDerivAt (fun s => G (b s)) (star d * C (b t) + d * D (b t)) t)
    (hg : ∀ c z : ℂ, ‖c‖ = 1 → G (c*z) = star c * G z) (r : ℝ) :
    G r = (r : ℂ) * (C r - D r) := by
  let q (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  have hq : HasDerivAt q Complex.I 0 := by
    simpa [q] using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
  have hq0 : q 0 = 1 := by simp [q]
  have hnorm (t : ℝ) : ‖q t‖ = 1 := by simp [q, Complex.norm_exp]
  have hOrbit := hd (fun t => q t * (r : ℂ)) 0 (Complex.I * (r : ℂ)) (hq.mul_const _)
  have hRhs := hq.star.mul_const (G r)
  have heq : (fun t : ℝ => G (q t * r)) = fun t => star (q t) * G r :=
    funext (fun t => hg _ _ (hnorm t))
  rw [heq] at hOrbit
  have h := hOrbit.unique hRhs
  simp only [hq0, one_mul, star_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination h

/-- The expression `r Re G(r)` is nondecreasing on the nonnegative real ray.
Together with its value at zero this gives a nonnegative radial derivative. -/
theorem gradient_re_nonneg (G C D : ℂ → ℂ)
    (hd : ∀ (b : ℝ → ℂ) (t : ℝ) (d : ℂ), HasDerivAt b d t →
      HasDerivAt (fun s => G (b s)) (star d * C (b t) + d * D (b t)) t)
    (hg : ∀ c z : ℂ, ‖c‖ = 1 → G (c*z) = star c * G z)
    (hC : ∀ z, 0 ≤ (C z).re) (r : ℝ) (hr : 0 < r) : 0 ≤ (G r).re := by
  have hray (t : ℝ) : HasDerivAt (fun s : ℝ => (G s).re) ((C t).re + (D t).re) t := by
    have hx := hd (fun s : ℝ => (s : ℂ)) t 1 (by simpa using (hasDerivAt_id t).ofReal_comp)
    simpa [Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hx
  have hweighted (t : ℝ) : HasDerivAt (fun s : ℝ => s * (G s).re) (2*t*(C t).re) t := by
    apply ((hasDerivAt_id t).mul (hray t)).congr_deriv
    have h := congrArg Complex.re (angular_gradient_identity G C D hd hg t)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re] at h
    rw [h]
    simp only [id_eq]
    ring
  have hm : MonotoneOn (fun s : ℝ => s * (G s).re) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hweighted t).continuousAt.continuousWithinAt
    · exact fun t _ => (hweighted t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hweighted t).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (show (0 : ℝ) < t from ht).le) (hC t)
  have hn := hm (a := 0) (b := r) (by simp) hr.le hr.le
  simp only [zero_mul] at hn
  exact nonneg_of_mul_nonneg_right hn hr

theorem monotoneOn_of_gauge_gradient (F : ℝ → ℝ) (G C D : ℂ → ℂ)
    (hF : ∀ t : ℝ, HasDerivAt F (2 * (G t).re) t)
    (hd : ∀ (b : ℝ → ℂ) (t : ℝ) (d : ℂ), HasDerivAt b d t →
      HasDerivAt (fun s => G (b s)) (star d * C (b t) + d * D (b t)) t)
    (hg : ∀ c z : ℂ, ‖c‖ = 1 → G (c*z) = star c * G z)
    (hC : ∀ z, 0 ≤ (C z).re) : MonotoneOn F (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t _ => (hF t).continuousAt.continuousWithinAt
  · exact fun t _ => (hF t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hF t).deriv]
    exact mul_nonneg (by norm_num) (gradient_re_nonneg G C D hd hg hC t ht)

end BishopOperators.Radial

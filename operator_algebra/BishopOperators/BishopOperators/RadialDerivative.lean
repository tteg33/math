import BishopOperators.RadialResolvent
import OAI.Analysis.IrrationalRotation.Operators.TracialLogNormSquare

/-! Directional derivatives of the regularized logarithmic determinant. -/

open OAI.Invariant233
open scoped CStarAlgebra

namespace BishopOperators.Radial
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- The complex derivative of the trace-log is represented by this resolvent trace. -/
def gradient (τ : TracialState A) (b : A) (ε : ℝ) : ℂ :=
  τ (resolvent b ε * star b)

/-- Coefficient of the conjugate direction in the derivative of the gradient. -/
def conjugateCoefficient (τ : TracialState A) (b : A) (ε : ℝ) : ℂ :=
  let R := resolvent b ε
  τ (R - R * b * R * star b)

/-- Coefficient of the holomorphic direction in the derivative of the gradient. -/
def directCoefficient (τ : TracialState A) (b : A) (ε : ℝ) : ℂ :=
  -(τ (resolvent b ε * star b * resolvent b ε * star b))

variable [PartialOrder A] [StarOrderedRing A]

theorem conjugateCoefficient_re_nonneg (τ : TracialState A) (b : A) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (conjugateCoefficient τ b ε).re := by
  have h : resolvent b ε - resolvent b ε * b * resolvent b ε * star b =
      ε • (resolvent b ε * resolvent (star b) ε) := by
    calc
      _ = resolvent b ε * (1 - b * resolvent b ε * star b) := by
          rw [mul_sub, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [one_sub_mul_resolvent_star b hε, mul_smul_comm]
  change 0 ≤ (τ.toContinuousLinearMap _).re
  rw [h, τ.toContinuousLinearMap.map_smul_of_tower]
  simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using mul_nonneg hε.le (re_trace_mul_nonneg τ
      (resolvent_positive b hε).nonneg (resolvent_positive (star b) hε).nonneg)

omit [PartialOrder A] [StarOrderedRing A] in
private theorem hasDerivAt_ring_inverse {f : ℝ → A} {d : A} {t : ℝ}
    (hf : HasDerivAt f d t) (hu : IsUnit (f t)) :
    HasDerivAt (fun y => Ring.inverse (f y)) (-(Ring.inverse (f t) * d * Ring.inverse (f t))) t := by
  have h : HasFDerivAt Ring.inverse _ (f t) := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  simpa [← Ring.inverse_unit hu.unit, hu.unit_spec, mul_assoc] using! h.comp_hasDerivAt t hf

/-- Along a scalar perturbation of an operator, the derivative splits into
the direction and its complex conjugate. -/
theorem hasDerivAt_gradient (τ : TracialState A) {b : ℝ → A} {t ε : ℝ} (hε : 0 < ε)
    {d : ℂ} (hb : HasDerivAt b (d • (1 : A)) t) :
    HasDerivAt (fun s => gradient τ (b s) ε)
      (star d * conjugateCoefficient τ (b t) ε + d * directCoefficient τ (b t) ε) t := by
  have hsq := (hb.star.mul hb).add_const (ε • (1 : A))
  have hinv := hasDerivAt_ring_inverse hsq (square_positive (b t) hε).isUnit
  have hh := (τ.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hinv.mul hb.star)
  change HasDerivAt (fun s => gradient τ (b s) ε) (τ.toContinuousLinearMap
    (-(resolvent (b t) ε * (star (d • (1:A)) * b t + star (b t) * (d • (1:A))) *
      resolvent (b t) ε) * star (b t) + resolvent (b t) ε * star (d • (1:A)))) t at hh
  apply hh.congr_deriv
  simp only [conjugateCoefficient, directCoefficient, star_smul, star_one, mul_add, add_mul,
    neg_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, map_neg, map_smul,
    map_sub, smul_eq_mul]
  ring

omit [PartialOrder A] [StarOrderedRing A] in
private theorem map_ring_inverse (e : A →⋆ₐ[ℂ] A) {a : A} (ha : IsUnit a) :
    e (Ring.inverse a) = Ring.inverse (e a) := by
  apply (ha.map e).mul_right_inj.mp
  rw [← map_mul, Ring.mul_inverse_cancel _ ha, map_one, Ring.mul_inverse_cancel _ (ha.map e)]

/-- The regularized resolvent trace rotates by the conjugate scalar under a
trace-preserving gauge action on the original operator. -/
theorem gradient_gauge_orbit (τ : TracialState A) (a : A) {ε : ℝ} (hε : 0 < ε)
    (hgauge : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A,
      (∀ x, τ (e x) = τ x) ∧ e a = c • a)
    (c z : ℂ) (hc : ‖c‖ = 1) :
    gradient τ (algebraMap ℂ A (c*z) - a) ε =
      star c * gradient τ (algebraMap ℂ A z - a) ε := by
  obtain ⟨e, hτ, he⟩ := hgauge (star c) (by simpa using hc)
  let b := algebraMap ℂ A z - a
  have hs : star c * c = 1 := by simp [Complex.conj_mul', hc]
  have hc' : c * star c = 1 := (mul_comm _ _).trans hs
  have hb : algebraMap ℂ A (c*z) - a = c • e b := by
    have hz : e (algebraMap ℂ A z) = algebraMap ℂ A z := e.commutes z
    simp only [b, map_sub, hz, he, smul_sub, smul_smul, hc', one_smul]
    rw [Algebra.smul_def, map_mul]
  have hq : square (c • e b) ε = e (square b ε) := by
    simp only [square, star_smul, smul_mul_smul, hs, one_smul, map_add, map_mul, map_star]
    congr 1
    calc
      ε • (1 : A) = ε • e (1 : A) := by rw [map_one]
      _ = e (ε • (1 : A)) := (e.toAlgHom.map_smul_of_tower ε 1).symm
  have hi : resolvent (c • e b) ε = e (resolvent b ε) := by
    rw [resolvent, hq, ← map_ring_inverse e (square_positive b hε).isUnit]
    rfl
  rw [hb, gradient, hi, star_smul, mul_smul_comm, ← map_star, ← map_mul]
  change τ.toContinuousLinearMap (star c • e (resolvent b ε * star b)) = _
  rw [map_smul, smul_eq_mul]
  exact congrArg (fun v : ℂ => star c * v) (hτ _)

variable [Nontrivial A]

/-- The real derivative along the real scalar line is twice the real part of the gradient. -/
theorem hasDerivAt_re_trace_log_square (τ : TracialState A) (a : A) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) :
    HasDerivAt (fun t : ℝ => (τ (CFC.log (square (t • (1 : A) - a) ε))).re)
      (2 * (gradient τ (r • (1 : A) - a) ε).re) r := by
  let b (t : ℝ) := t • (1 : A) - a
  have hb (t : ℝ) : HasDerivAt b 1 t := by
    simpa [b] using ((hasDerivAt_id t).smul_const (1 : A)).sub_const a
  have hsq (t : ℝ) : HasDerivAt (fun s => square (b s) ε)
      (b t + star (b t)) t := by
    simpa [square] using ((hb t).star.mul (hb t)).add_const (ε • (1:A))
  have hlog := CFCLogSeries.hasDerivAt_trace_log_of_normalization τ
    (fun t => square_positive (b t) hε) hsq
    (x := r) ((hb r).continuousAt.add (hb r).continuousAt.star)
    (exists_pos_norm_one_sub_smul_lt_one (square_positive (b r) hε))
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hlog
  apply hre.congr_deriv
  have hconj : τ (resolvent (b r) ε * b r) = star (gradient τ (b r) ε) := by
    rw [gradient, ← τ.map_star, star_mul, star_star, (resolvent_positive (b r) hε).isSelfAdjoint.star_eq]
    exact τ.tracial _ _
  change (τ.toContinuousLinearMap (resolvent (b r) ε * (b r + star (b r)))).re = _
  rw [mul_add, map_add]
  change (τ (resolvent (b r) ε * b r) + gradient τ (b r) ε).re = _
  rw [hconj]
  simp [two_mul, b]

end
end BishopOperators.Radial

import OAI.Analysis.IrrationalRotation.Operators.TracialLogNormSquare
import OAI.Analysis.IrrationalRotation.Spectral.TracialInvertibleDeterminant

/-!
# Trace-log additivity along invertible paths

Left multiplication by a fixed invertible factor preserves the logarithmic
derivative of the Fuglede–Kadison determinant. Positive invertibles are joined
to the identity by an explicit polynomial path.
-/

noncomputable section

open OAI.Invariant233
open scoped Topology ENNReal CStarAlgebra

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

private theorem trace_log_mul_of_unit_path [PartialOrder A] [StarOrderedRing A]
    (τ : TracialState A) {a : A} (ha : IsUnit a) (g dg : ℝ → A)
    (hu : ∀ t, IsUnit (g t)) (hg : ∀ t, HasDerivAt g (dg t) t) (hdg : Continuous dg)
    {t₀ t₁ : ℝ} (hg₀ : g t₀ = 1) :
    (τ (CFC.log (star (a * g t₁) * (a * g t₁)))).re =
      (τ (CFC.log (star a * a))).re + (τ (CFC.log (star (g t₁) * g t₁))).re := by
  let f (t : ℝ) := a * g t
  let d (t : ℝ) := a * dg t
  let F (t : ℝ) := (τ (CFC.log (star (f t) * f t))).re -
    (τ (CFC.log (star (g t) * g t))).re
  have hf (t : ℝ) : HasDerivAt f (d t) t := (hg t).const_mul a
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have h₁ := CFCLogSeries.hasDerivAt_re_trace_log_normSquare τ
      (fun t => ha.mul (hu t) : ∀ t, IsUnit (f t)) hf (x := t) (continuous_const.mul hdg).continuousAt
    have h₂ := CFCLogSeries.hasDerivAt_re_trace_log_normSquare τ hu hg hdg.continuousAt (x := t)
    have hcan : Ring.inverse (f t) * d t = Ring.inverse (g t) * dg t := by
      dsimp [f, d]
      rw [Ring.inverse_mul (.inl ha)]
      simp only [mul_assoc, ← mul_assoc (Ring.inverse a) a (dg t), Ring.inverse_mul_cancel a ha, one_mul]
    have h := h₁.sub h₂
    change HasDerivAt F (2 * (τ (Ring.inverse (f t) * d t)).re -
      2 * (τ (Ring.inverse (g t) * dg t)).re) t at h
    rwa [hcan, sub_self] at h
  have hv := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv)
    t₁ t₀
  simp only [F, f, hg₀, mul_one, star_one, CFC.log_one, map_zero, Complex.zero_re, sub_zero] at hv
  linarith

/-- Multiplicativity when the right factor is joined to the identity by a
continuously differentiable path of units. -/
theorem determinant_mul_of_unit_path (τ : TracialState A) {a : A} (ha : IsUnit a)
    (g dg : ℝ → A) (hu : ∀ t, IsUnit (g t)) (hg : ∀ t, HasDerivAt g (dg t) t)
    (hdg : Continuous dg) {t₀ t₁ : ℝ} (hg₀ : g t₀ = 1) :
    fugledeKadisonDeterminant τ (a * g t₁) =
      fugledeKadisonDeterminant τ a * fugledeKadisonDeterminant τ (g t₁) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  rw [fugledeKadisonDeterminant_of_isUnit τ _ (ha.mul (hu _)),
    fugledeKadisonDeterminant_of_isUnit τ _ ha, fugledeKadisonDeterminant_of_isUnit τ _ (hu _),
    trace_log_mul_of_unit_path τ ha g dg hu hg hdg hg₀, add_div, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Additivity of the trace logarithm under congruence by a positive
invertible element. Both sides use the C*-algebra functional calculus. -/
theorem trace_log_positive_congruence [PartialOrder A] [StarOrderedRing A]
    (τ : TracialState A) {c d : A} (hc : IsStrictlyPositive c) (hd : IsStrictlyPositive d) :
    (τ (CFC.log (c * d * c))).re =
      (τ (CFC.log (c * c))).re + (τ (CFC.log d)).re := by
  let g (t : ℝ) := (1 - t) ^ 2 • (1 : A) + t ^ 2 • c
  let dg (t : ℝ) := (-(2 * (1 - t))) • (1 : A) + (2 * t) • c
  have hu (t : ℝ) : IsUnit (g t) := by
    by_cases ht : t = 1
    · simpa [g, ht] using hc.isUnit
    have h₁ : IsStrictlyPositive ((1 - t) ^ 2 • (1 : A)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact isStrictlyPositive_algebraMap (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ht)))
    exact (h₁.add_nonneg (smul_nonneg (sq_nonneg _) hc.nonneg)).isUnit
  have hg (t : ℝ) : HasDerivAt g (dg t) t := by
    have h₁ := (((hasDerivAt_id t).const_sub 1).pow 2).smul_const (1 : A)
    have h₂ := ((hasDerivAt_id t).pow 2).smul_const c
    have h := h₁.add h₂
    convert! h using 1
    simp [dg]
  have hdg : Continuous dg := by dsimp [dg]; fun_prop
  have ha : IsStrictlyPositive (CFC.sqrt d) := by cfc_tac
  have hv := trace_log_mul_of_unit_path τ ha.isUnit g dg hu hg hdg (t₀ := 0) (t₁ := 1) (by simp [g])
  have hs := (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq
  simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
    one_pow, one_smul, zero_add, star_mul, hs, hc.isSelfAdjoint.star_eq,
    mul_assoc, ← mul_assoc (CFC.sqrt d) (CFC.sqrt d), CFC.sqrt_mul_sqrt_self d hd.nonneg] at hv
  simpa [mul_assoc, add_comm] using hv

end BishopOperators

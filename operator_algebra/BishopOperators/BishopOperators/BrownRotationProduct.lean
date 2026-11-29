import BishopOperators.BrownRotationProductPath
import BishopOperators.TraceLogSwap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-!
# A lower product bound for the Fuglede–Kadison determinant

Two scalar regularizations make both factors strictly positive. Bounds on
their norms let us compare their product to a prescribed regularization of
the original product. The comparison works even if either factor is singular.
-/

noncomputable section

open OAI.Invariant233
open scoped Topology ENNReal CStarAlgebra

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

omit [Nontrivial A] in
private theorem positive_regularized_square [PartialOrder A] [StarOrderedRing A]
    (a : A) {t : ℝ} (ht : 0 < t) :
    IsStrictlyPositive (star a * a + t • (1 : A)) :=
  (isStrictlyPositive_one.smul ht).nonneg_add (star_mul_self_nonneg a)

omit [Nontrivial A] in
private theorem smul_square_bound [PartialOrder A] [StarOrderedRing A]
    (b : A) {t u : ℝ} (ht : 0 ≤ t) (hu : t * ‖b‖ ^ 2 ≤ u) :
    t • (star b * b) ≤ u • (1 : A) := by
  have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq b
  rw [Algebra.algebraMap_eq_smul_one] at h
  calc
    t • (star b * b) ≤ t • (‖b‖ ^ 2 • (1 : A)) := smul_le_smul_of_nonneg_left h ht
    _ = (t * ‖b‖ ^ 2) • (1 : A) := smul_smul _ _ _
    _ ≤ u • (1 : A) := smul_le_smul_of_nonneg_right hu zero_le_one

private theorem regularization_scale_bound (u r : ℝ) (hu : 0 ≤ u) :
    u / (r ^ 2 + 1) * r ^ 2 ≤ u := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- For every positive regularization of `ab`, choose small positive
regularizations of `a` and `b` whose two trace logarithms are bounded
above by the prescribed regularized trace logarithm of `ab`. -/
theorem exists_regularized_product_lower [PartialOrder A] [StarOrderedRing A]
    (τ : TracialState A)
    (hswap : ∀ (x : A) {v : ℝ}, 0 < v →
      τ (CFC.log (star x * x + v • 1)) = τ (CFC.log (x * star x + v • 1)))
    (a b : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : {t : ℝ // 0 < t}, ∃ v : {t : ℝ // 0 < t},
      (τ (CFC.log (star a * a + s.val • 1))).re +
      (τ (CFC.log (star b * b + v.val • 1))).re ≤
      (τ (CFC.log (star (a * b) * (a * b) + ε • 1))).re := by
  let u := ε / 2
  let s := u / (‖b‖ ^ 2 + 1)
  have hu : 0 < u := half_pos hε
  have hs : 0 < s := div_pos hu (by positivity)
  let c := CFC.sqrt (star a * a + s • 1)
  have hₐ := positive_regularized_square a hs
  have hc : IsStrictlyPositive c := hₐ.sqrt _
  have hc' : star c = c := hc.isSelfAdjoint.star_eq
  have hcc : c * c = star a * a + s • 1 := CFC.sqrt_mul_sqrt_self _ hₐ.nonneg
  let v := u / (‖c‖ ^ 2 + 1)
  have hv : 0 < v := div_pos hu (by positivity)
  let d := b * star b + v • 1
  have hd : IsStrictlyPositive d := by
    simpa only [d, star_star] using positive_regularized_square (star b) hv
  refine ⟨⟨s, hs⟩, ⟨v, hv⟩, ?_⟩
  have hcmp₁ : star (c * b) * (c * b) + u • 1 ≤ star (a * b) * (a * b) + ε • 1 := by
    have hbase : star (c * b) * (c * b) =
        star (a * b) * (a * b) + s • (star b * b) := by
      calc
        _ = star b * (c * c) * b := by simp only [star_mul, hc', mul_assoc]
        _ = _ := by rw [hcc]; simp [mul_add, add_mul, mul_assoc]
    rw [hbase, add_assoc, ← show u + u = ε by dsimp [u]; ring, add_smul]
    exact add_le_add le_rfl (add_le_add
      (smul_square_bound b hs.le (regularization_scale_bound u _ hu.le)) le_rfl)
  have hcmp₂ : c * d * c ≤ (c * b) * star (c * b) + u • 1 := by
    have heq : c * d * c = (c * b) * star (c * b) + v • (star c * c) := by
      simp [d, mul_add, add_mul, star_mul, hc', mul_assoc]
    rw [heq]
    exact add_le_add le_rfl (smul_square_bound c hv.le (regularization_scale_bound u _ hu.le))
  have hcdc : IsStrictlyPositive (c * d * c) :=
    ⟨by simpa only [hc'] using star_left_conjugate_nonneg hd.nonneg c,
      (hc.isUnit.mul hd.isUnit).mul hc.isUnit⟩
  calc
    _ = (τ (CFC.log (c * d * c))).re := by
      rw [trace_log_positive_congruence τ hc hd, hcc, hswap b hv]
    _ ≤ (τ (CFC.log ((c * b) * star (c * b) + u • 1))).re :=
      τ.re_mono (CFC.log_le_log hcmp₂ hcdc)
    _ = (τ (CFC.log (star (c * b) * (c * b) + u • 1))).re :=
      congrArg Complex.re (hswap (c * b) hu).symm
    _ ≤ _ := τ.re_mono (CFC.log_le_log hcmp₁ (positive_regularized_square _ hu))

/-- The lower multiplicative estimate needed for polynomial root products. -/
theorem determinant_mul_ge (τ : TracialState A)
    (a b : A) : fugledeKadisonDeterminant τ a * fugledeKadisonDeterminant τ b ≤
      fugledeKadisonDeterminant τ (a * b) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  unfold fugledeKadisonDeterminant
  apply le_iInf
  intro ε
  obtain ⟨s, v, h⟩ := exists_regularized_product_lower τ (tracial_log_star_mul_add_eq τ) a b ε.property
  refine (mul_le_mul' (iInf_le _ s) (iInf_le _ v)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith

private theorem regularized_product_upper [PartialOrder A] [StarOrderedRing A]
    (τ : TracialState A) (a b : A) {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    (τ (CFC.log (star (a * b) * (a * b) + (s * v) • 1))).re ≤
      (τ (CFC.log (star a * a + s • 1))).re +
      (τ (CFC.log (star b * b + v • 1))).re := by
  let c := CFC.sqrt (star a * a + s • 1)
  have hₐ := positive_regularized_square a hs
  have hc : IsStrictlyPositive c := hₐ.sqrt _
  have hc' : star c = c := hc.isSelfAdjoint.star_eq
  have hcc : c * c = star a * a + s • 1 := CFC.sqrt_mul_sqrt_self _ hₐ.nonneg
  let d := b * star b + v • 1
  have hd : IsStrictlyPositive d := by
    simpa only [d, star_star] using positive_regularized_square (star b) hv
  have h₁ : star (a * b) * (a * b) ≤ star (c * b) * (c * b) := by
    have h₁' : star b * (star a * a) * b ≤ star b * (c * c) * b := by
      rw [hcc]
      exact star_left_conjugate_le_conjugate (le_add_of_nonneg_right (smul_nonneg hs.le zero_le_one)) _
    simpa only [star_mul, hc', mul_assoc] using h₁'
  have h₂ : (c * b) * star (c * b) + (s * v) • 1 ≤ c * d * c := by
    have heq : c * d * c = (c * b) * star (c * b) + v • (c * c) := by
      simp [d, mul_add, add_mul, star_mul, hc', mul_assoc]
    rw [heq, hcc]
    apply add_le_add le_rfl
    rw [mul_comm s v, ← smul_smul]
    exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_left (star_mul_self_nonneg _)) hv.le
  have hu := mul_pos hs hv
  calc
    _ ≤ (τ (CFC.log (star (c * b) * (c * b) + (s * v) • 1))).re :=
      τ.re_mono (CFC.log_le_log (add_le_add h₁ le_rfl) (positive_regularized_square _ hu))
    _ = (τ (CFC.log ((c * b) * star (c * b) + (s * v) • 1))).re :=
      congrArg Complex.re (tracial_log_star_mul_add_eq τ _ hu)
    _ ≤ (τ (CFC.log (c * d * c))).re := by
      apply τ.re_mono (CFC.log_le_log h₂ _)
      simpa only [star_star] using positive_regularized_square (star (c * b)) hu
    _ = _ := by
      rw [trace_log_positive_congruence τ hc hd, hcc, tracial_log_star_mul_add_eq τ b hv]

/-- Multiplicativity of the Fuglede–Kadison determinant for arbitrary factors,
including the zero determinant case. -/
theorem determinant_mul (τ : TracialState A) (a b : A) :
    fugledeKadisonDeterminant τ (a * b) =
      fugledeKadisonDeterminant τ a * fugledeKadisonDeterminant τ b := by
  apply le_antisymm _ (determinant_mul_ge τ a b)
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let F (x : A) (t : {r : ℝ // 0 < r}) := ENNReal.ofReal
    (Real.exp ((τ (CFC.log (star x * x + t.val • 1))).re / 2))
  change (⨅ t, F (a * b) t) ≤ (⨅ t, F a t) * ⨅ t, F b t
  have hfin : (⨅ t, F b t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le (F b) ⟨1, zero_lt_one⟩)
  rw [ENNReal.iInf_mul (fun ht => (hfin ht).elim)]
  apply le_iInf
  intro s
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  apply le_iInf
  intro v
  refine (iInf_le (F (a * b)) ⟨s.val * v.val, mul_pos s.property v.property⟩).trans ?_
  dsimp only [F]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [regularized_product_upper τ a b s.property v.property]

/-- The determinant of every nonnegative integral power. -/
theorem determinant_pow (τ : TracialState A) (a : A) (n : ℕ) :
    fugledeKadisonDeterminant τ (a ^ n) = fugledeKadisonDeterminant τ a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, fugledeKadisonDeterminant_of_isUnit τ _ isUnit_one]
    simp [CFC.log_one]
  | succ n ih => rw [pow_succ, determinant_mul, ih, pow_succ]

/-- Inversion of an invertible operator inverts its determinant. -/
theorem determinant_inverse (τ : TracialState A) (a : A) (ha : IsUnit a) :
    fugledeKadisonDeterminant τ (Ring.inverse a) = (fugledeKadisonDeterminant τ a)⁻¹ := by
  have hfin : fugledeKadisonDeterminant τ a ≠ ⊤ := by
    rw [fugledeKadisonDeterminant_of_isUnit τ a ha]
    exact ENNReal.ofReal_ne_top
  rw [← one_div, ENNReal.eq_div_iff (fugledeKadisonDeterminant_pos_of_isUnit τ a ha).ne' hfin,
    ← determinant_mul, Ring.mul_inverse_cancel a ha, fugledeKadisonDeterminant_of_isUnit τ _ isUnit_one]
  simp [CFC.log_one]

end BishopOperators

import BishopOperators.BrownRotationProduct
import BishopOperators.BrownRotationExterior

/-! A uniform upper bound on the regularized Gram logarithms of powers.
Truncation of the one-step Gram spectrum at one carries all the linear
growth, leaving a single additive constant independent of the exponent. -/

noncomputable section
open OAI.Invariant233 Set
open scoped CStarAlgebra

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A]

private theorem tracial_log_gram_one_swap (τ : TracialState A) (a : A) :
    (τ (CFC.log (star a * a + 1))).re = (τ (CFC.log (a * star a + 1))).re := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : Nontrivial A := nontrivial_of_tracialState τ
  simpa only [one_smul] using congrArg Complex.re (tracial_log_star_mul_add_eq τ a one_pos)

/-- The additive cost of multiplying by a factor is the positive log part of
its Gram spectrum. Singular factors are allowed. -/
theorem trace_softplus_gram_mul_le (τ : TracialState A) (a b : A) :
    (τ (CFC.log (star (a*b)*(a*b)+1))).re ≤
      (τ (cfc (fun x : ℝ => Real.log (max 1 x)) (star a*a))).re +
      (τ (CFC.log (star b*b+1))).re := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : Nontrivial A := nontrivial_of_tracialState τ
  let G := star a*a
  let D := cfc (fun x : ℝ => max 1 x) G
  have hG : IsSelfAdjoint G := (star_mul_self_nonneg a).isSelfAdjoint
  have h1D : 1 ≤ D := one_le_cfc _ G (fun x _ => le_max_left 1 x) (by fun_prop) hG
  have hD : IsStrictlyPositive D := isStrictlyPositive_one.of_le h1D
  have hGD : G ≤ D := by
    have h := cfc_mono (a := G) (f := fun x : ℝ => x) (g := fun x => max 1 x)
      (fun x _ => le_max_right 1 x) (by fun_prop) (by fun_prop)
    simpa only [cfc_id' ℝ G hG] using h
  let c := CFC.sqrt D
  have hc : IsStrictlyPositive c := by dsimp [c]; cfc_tac
  have hcc : c*c=D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hc' := hc.isSelfAdjoint.star_eq
  have h₁ : star (a*b)*(a*b) ≤ star (c*b)*(c*b) := by
    have h := star_left_conjugate_le_conjugate hGD b
    simpa only [G, ← hcc, star_mul, hc', mul_assoc] using h
  have h₂ : (c*b)*star (c*b)+1 ≤ c*(b*star b+1)*c := by
    have he : c*(b*star b+1)*c = (c*b)*star (c*b)+D := by
      rw [← hcc, star_mul, hc', mul_add, add_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
    rw [he]
    exact add_le_add le_rfl h1D
  have hlog : CFC.log D = cfc (fun x : ℝ => Real.log (max 1 x)) G := by
    change cfc Real.log (cfc (fun x : ℝ => max 1 x) G) = _
    apply (cfc_comp' Real.log (fun x : ℝ => max 1 x) G _ (by fun_prop) hG).symm
    apply Real.continuousOn_log.mono
    rintro _ ⟨x, _, rfl⟩
    exact ne_of_gt (zero_lt_one.trans_le (le_max_left 1 x))
  calc
    _ ≤ (τ (CFC.log (star (c*b)*(c*b)+1))).re := τ.re_mono (CFC.log_le_log
      (add_le_add h₁ le_rfl) (IsStrictlyPositive.nonneg_add (star_mul_self_nonneg _) isStrictlyPositive_one))
    _ = _ := tracial_log_gram_one_swap τ (c*b)
    _ ≤ (τ (CFC.log (c*(b*star b+1)*c))).re := τ.re_mono (CFC.log_le_log h₂
      (IsStrictlyPositive.nonneg_add (mul_star_self_nonneg _) isStrictlyPositive_one))
    _ = _ := by
      rw [trace_log_positive_congruence τ hc
        (IsStrictlyPositive.nonneg_add (mul_star_self_nonneg b) isStrictlyPositive_one),
        hcc, hlog, ← tracial_log_gram_one_swap τ b]

/-- The regularization error in the power estimate stays bounded by log 2
for every exponent and every one-step factor. -/
theorem trace_softplus_gram_pow_le (τ : TracialState A) (a : A) (n : ℕ) :
    (τ (CFC.log (star (a^n)*(a^n)+1))).re ≤
      (n:ℝ)*(τ (cfc (fun x : ℝ => Real.log (max 1 x)) (star a*a))).re + Real.log 2 := by
  induction n with
  | zero =>
    simp only [pow_zero, star_one, one_mul, Nat.cast_zero, zero_mul, zero_add]
    rw [show (1:A)+1 = algebraMap ℝ A (1+1) by rw [map_add, map_one], CFC.log_algebraMap,
      Algebra.algebraMap_eq_smul_one]
    change (τ.toContinuousLinearMap (Real.log (1+1) • (1:A))).re ≤ _
    rw [τ.toContinuousLinearMap.map_smul_of_tower, τ.map_one]
    norm_num [Complex.real_smul, Complex.log_re]
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ]
    exact (trace_softplus_gram_mul_le τ a (a^n)).trans (by linarith)

end BishopOperators

import OAI.Analysis.IrrationalRotation.Operators.TracialLogNormSquare
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Equality of the two regularized squared-modulus trace logarithms

Along the paths obtained by scaling the operator, cyclicity of the trace
and the resolvent push-through identity identify the derivatives. At scale
zero both logarithms have the same scalar argument.
-/

noncomputable section

open OAI.Invariant233
open scoped Ring CStarAlgebra

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]

private def scaledRegularization (ε t : ℝ) (q : A) : A := t^2 • q + ε • 1

omit [Nontrivial A] in
private theorem regularization_pos {ε : ℝ} (he : 0 < ε) (t : ℝ) {q : A} (hq : 0 ≤ q) :
    IsStrictlyPositive (scaledRegularization ε t q) :=
  IsStrictlyPositive.nonneg_add (smul_nonneg (sq_nonneg _) hq)
    (IsStrictlyPositive.smul he isStrictlyPositive_one)

private theorem regularization_trace_deriv (τ : TracialState A) {ε : ℝ} (he : 0 < ε)
    (q : A) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (fun s => τ (CFC.log (scaledRegularization ε s q)))
      (τ (Ring.inverse (scaledRegularization ε t q) * ((2 * t) • q))) t := by
  have hd (u : ℝ) : HasDerivAt (fun s => scaledRegularization ε s q) ((2*u) • q) u := by
    simpa [scaledRegularization] using (((hasDerivAt_pow 2 u).smul_const q).add_const (ε • (1 : A)))
  exact CFCLogSeries.hasDerivAt_trace_log_of_normalization τ (fun s => regularization_pos he s hq)
    hd (by fun_prop) (exists_pos_norm_one_sub_smul_lt_one (regularization_pos he t hq))

/-- Tracial logarithms of the two `ε`-regularized squared moduli coincide. -/
theorem tracial_log_star_mul_add_eq (τ : TracialState A) (x : A) {ε : ℝ} (hε : 0 < ε) :
    τ (CFC.log (star x * x + ε • 1)) = τ (CFC.log (x * star x + ε • 1)) := by
  let P := fun t => scaledRegularization ε t (star x * x)
  let Q := fun t => scaledRegularization ε t (x * star x)
  have hP (t : ℝ) := regularization_pos hε t (star_mul_self_nonneg x)
  have hQ (t : ℝ) := regularization_pos hε t (mul_star_self_nonneg x)
  have hswap (t : ℝ) : x * Ring.inverse (P t) = Ring.inverse (Q t) * x := by
    have hpq : x * P t = Q t * x := by
      simp only [P, Q, scaledRegularization, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, mul_assoc]
    apply (hQ t).isUnit.mul_right_inj.mp
    calc
      Q t * (x * Ring.inverse (P t)) = (x * P t) * Ring.inverse (P t) := by rw [← mul_assoc, hpq]
      _ = x := by rw [mul_assoc, Ring.mul_inverse_cancel _ (hP t).isUnit, mul_one]
      _ = Q t * (Ring.inverse (Q t) * x) := by rw [← mul_assoc, Ring.mul_inverse_cancel _ (hQ t).isUnit, one_mul]
  have hcyc (t : ℝ) : τ (Ring.inverse (P t) * (star x * x)) = τ (Ring.inverse (Q t) * (x * star x)) := by
    calc
      _ = τ (x * (Ring.inverse (P t) * star x)) := by rw [← mul_assoc, τ.tracial]
      _ = τ (Ring.inverse (Q t) * (x * star x)) := by rw [← mul_assoc, hswap, mul_assoc]
  let f := fun t => τ (CFC.log (P t)) - τ (CFC.log (Q t))
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h1 := regularization_trace_deriv τ hε _ (star_mul_self_nonneg x) t
    have h2 := regularization_trace_deriv τ hε _ (mul_star_self_nonneg x) t
    apply (h1.sub h2).congr_deriv
    apply sub_eq_zero.mpr
    change τ.toContinuousLinearMap (Ring.inverse (P t) * ((2*t) • (star x * x))) =
      τ.toContinuousLinearMap (Ring.inverse (Q t) * ((2*t) • (x * star x)))
    rw [mul_smul_comm, mul_smul_comm, τ.toContinuousLinearMap.map_smul_of_tower,
      τ.toContinuousLinearMap.map_smul_of_tower]
    exact congrArg (fun c : ℂ => (2*t) • c) (hcyc t)
  have h := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) 1 0
  apply sub_eq_zero.mp
  simpa [f, P, Q, scaledRegularization] using h

end BishopOperators

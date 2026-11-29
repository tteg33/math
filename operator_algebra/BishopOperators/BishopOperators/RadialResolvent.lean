import OAI.Analysis.IrrationalRotation.Model.Spectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Algebraic identities for the gradients of the regularized logarithmic
determinants. The two positive resolvents appear in the radial derivative. -/

open OAI.Invariant233
open scoped CStarAlgebra Ring

namespace BishopOperators.Radial
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- The strictly positive regularization of the squared modulus. -/
def square (b : A) (ε : ℝ) : A := star b * b + ε • (1 : A)

/-- Resolvent of the regularized squared modulus. -/
def resolvent (b : A) (ε : ℝ) : A := Ring.inverse (square b ε)

section Order

variable [PartialOrder A] [StarOrderedRing A]

theorem square_positive (b : A) {ε : ℝ} (hε : 0 < ε) : IsStrictlyPositive (square b ε) :=
  IsStrictlyPositive.nonneg_add (star_mul_self_nonneg _) (IsStrictlyPositive.smul hε isStrictlyPositive_one)

theorem resolvent_positive (b : A) {ε : ℝ} (hε : 0 < ε) : IsStrictlyPositive (resolvent b ε) :=
  (square_positive b hε).ringInverse

/-- Cyclicity gives positivity of the trace of a product of positive operators. -/
theorem re_trace_mul_nonneg (τ : TracialState A) {p q : A} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ (τ (p * q)).re := by
  obtain ⟨u, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  obtain ⟨v, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq
  calc
    0 ≤ (τ (star (u * star v) * (u * star v))).re := τ.positive _
    _ = (τ ((v * (star u * u)) * star v)).re := by simp only [star_mul, star_star, mul_assoc]
    _ = (τ (star v * (v * (star u * u)))).re := by rw [τ.tracial (v * _) (star v)]
    _ = (τ ((star v * v) * (star u * u))).re := by rw [mul_assoc]
    _ = (τ ((star u * u) * (star v * v))).re := by rw [τ.tracial (star v * v) _]

/-- The complementary regularized range operator is a positive resolvent
for the opposite squared modulus. -/
theorem one_sub_mul_resolvent_star (b : A) {ε : ℝ} (hε : 0 < ε) :
    1 - b * resolvent b ε * star b = ε • resolvent (star b) ε := by
  have hb : square (star b) ε * b = b * square b ε := by
    simp [square, add_mul, mul_add, mul_assoc]
  have hi : square b ε * resolvent b ε = 1 :=
    Ring.mul_inverse_cancel _ (square_positive b hε).isUnit
  apply (square_positive (star b) hε).isUnit.mul_right_inj.mp
  calc
    square (star b) ε * (1 - b * resolvent b ε * star b) =
        square (star b) ε - ((square (star b) ε * b) * resolvent b ε) * star b := by
          simp only [mul_sub, mul_one, mul_assoc]
    _ = ε • (1 : A) := by rw [hb, mul_assoc b, hi]; simp [square]
    _ = square (star b) ε * (ε • resolvent (star b) ε) := by
      rw [mul_smul_comm, resolvent, Ring.mul_inverse_cancel _ (square_positive (star b) hε).isUnit]

end Order
end
end BishopOperators.Radial

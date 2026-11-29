import BishopOperators.Classical
import BishopOperators.Upstream.RegularizedLog
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Regularized trace of a weighted unitary

A tracial state on a compact coefficient algebra determines the regularized
trace of a coefficient times a unitary. For the discontinuous Bishop weight
the compact coefficient space is the interval [0,1]. Its coordinate is
continuous there and its pullback to the circle is the Bishop weight.
-/

noncomputable section

namespace BishopOperators

open MeasureTheory OAI.Invariant233
open scoped ENNReal

variable {A X Y : Type*} [CStarAlgebra A] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace Y] {μ : Measure Y}

/-- Restriction of a tracial state to the coefficient algebra computes its
regularized traces after right multiplication by any unitary. -/
theorem regularizedTrace_weighted_unitary (π : C(X, ℂ) →⋆ₐ[ℂ] A) (τ : TracialState A)
    (u : unitary A) (v : Y → X) (hτ : ∀ g : C(X, ℂ), (τ (π g)).re = ∫ y, (g (v y)).re ∂μ)
    (f : C(X, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    (τ (CFC.log (star (π f * (u : A)) * (π f * (u : A)) + ε • (1 : A)))).re =
      ∫ y, Real.log (‖f (v y)‖ ^ 2 + ε) ∂μ := by
  let ψ := (Unitary.conjStarAlgAut ℂ A u).symm.toStarAlgHom.comp π
  have hconj (g : C(X, ℂ)) : ψ g = star (u : A) * π g * u := rfl
  have htrace (g : C(X, ℂ)) : τ (ψ g) = τ (π g) := by
    rw [hconj, τ.tracial, ← mul_assoc, Unitary.mul_star_self_of_mem u.property, one_mul]
  have hco : (u : A) * ψ f = π f * u := by
    rw [hconj, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem u.property, one_mul]
  have hmod : star (π f * (u : A)) * (π f * (u : A)) = star (ψ f) * ψ f := by
    rw [← hco, star_mul, mul_assoc, ← mul_assoc (star (u : A)),
      Unitary.star_mul_self_of_mem u.property, one_mul]
  let : NormedAlgebra ℝ C(X, ℂ) := NormedAlgebra.restrictScalars ℝ ℂ C(X, ℂ)
  rw [hmod, ← Upstream.regularizedLog_map ψ f ε hε, htrace, hτ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have h := Upstream.regularizedLog_map (ContinuousMap.evalStarAlgHom ℂ ℂ (v y)) f ε hε
  have hx := h.trans (Upstream.regularizedLog_complex (f (v y)) ε)
  exact congrArg Complex.re hx

/-- Interval coordinate as a continuous function on the closed interval. -/
def intervalCoefficient : C(unitInterval, ℂ) :=
  ⟨fun t => (t.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

/-- Measurable interval coordinate in the representation of the circle. -/
def intervalValue (x : UnitAddCircle) : unitInterval :=
  ⟨(AddCircle.equivIco 1 0 x).val, (AddCircle.equivIco 1 0 x).property.1,
    (by simpa using (AddCircle.equivIco 1 0 x).property.2.le)⟩

/-- The ordinary trace on represented interval coefficients implies the
regularized weight identity used in the Bishop determinant. -/
theorem regularizedTrace_bishop (π : C(unitInterval, ℂ) →⋆ₐ[ℂ] A) (τ : TracialState A)
    (u : unitary A)
    (hτ : ∀ g : C(unitInterval, ℂ), (τ (π g)).re = ∫ x : UnitAddCircle, (g (intervalValue x)).re)
    {L : A} (hL : L = π intervalCoefficient * (u : A)) (ε : {r : ℝ // 0 < r}) :
    (τ (CFC.log (star L * L + ε.val • (1 : A)))).re =
      ∫ x : UnitAddCircle, Real.log (‖weight x‖ ^ 2 + ε.val) := by
  subst L
  exact regularizedTrace_weighted_unitary π τ u intervalValue hτ intervalCoefficient ε.val ε.property

end BishopOperators

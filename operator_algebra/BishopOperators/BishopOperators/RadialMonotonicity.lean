import BishopOperators.RadialGaugeCalculus
import BishopOperators.RadialDerivative
import BishopOperators.GaugeBrown

/-! Monotonicity of the Fuglede–Kadison determinant along a ray for an
operator admitting a trace-preserving gauge action. -/

noncomputable section

open OAI.Invariant233 Set
open scoped ENNReal CStarAlgebra

namespace BishopOperators.Radial

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
private theorem smul_real_one (t : ℝ) : (t : ℂ) • (1 : A) = t • (1 : A) :=
  IsScalarTower.algebraMap_smul ℂ t (1 : A)

theorem monotoneOn_regularizedLog (τ : TracialState A) (a : A) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A, (∀ x, τ (e x) = τ x) ∧ e a = c • a) :
    MonotoneOn (fun t : ℝ => (τ (CFC.log (square (t • (1 : A) - a) ε))).re) (Ici 0) := by
  let b (z : ℂ) := z • (1 : A) - a
  apply monotoneOn_of_gauge_gradient _
    (fun z => gradient τ (b z) ε) (fun z => conjugateCoefficient τ (b z) ε)
    (fun z => directCoefficient τ (b z) ε)
  · intro t
    simpa only [b, smul_real_one] using hasDerivAt_re_trace_log_square τ a hε t
  · intro f t d hd
    exact hasDerivAt_gradient τ hε ((hd.smul_const (1 : A)).sub_const a)
  · intro c z hc
    simpa only [b, Algebra.algebraMap_eq_smul_one] using gradient_gauge_orbit τ a hε hg c z hc
  · exact fun z => conjugateCoefficient_re_nonneg τ (b z) hε

/-- On the positive ray every regularization is monotone, and taking its infimum
retains the same order for the actual determinant. -/
theorem monotoneOn_determinant (τ : TracialState A) (a : A)
    (hg : ∀ c : ℂ, ‖c‖ = 1 → ∃ e : A →⋆ₐ[ℂ] A, (∀ x, τ (e x) = τ x) ∧ e a = c • a) :
    MonotoneOn (fun t : ℝ => fugledeKadisonDeterminant τ (a - algebraMap ℂ A (t : ℂ))) (Ici 0) := by
  intro t ht s hs hts
  unfold fugledeKadisonDeterminant
  apply iInf_mono
  intro ε
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hsquare (r : ℝ) : star (a - algebraMap ℂ A (r : ℂ)) * (a - algebraMap ℂ A (r : ℂ)) =
      star (r • (1 : A) - a) * (r • (1 : A) - a) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_real_one]
    conv_lhs => rw [← neg_sub (r • (1 : A)) a, star_neg, neg_mul_neg]
  simp only [hsquare]
  exact monotoneOn_regularizedLog τ a ε.property hg ht hs hts

end BishopOperators.Radial

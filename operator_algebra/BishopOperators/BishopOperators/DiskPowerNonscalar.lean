import BishopOperators.BrownRotationExterior
import BishopOperators.DiskPowerUpper
import BishopOperators.DiskPowerScalar
import BishopOperators.BrownRotationProduct
import HaagerupSchultz.PolynomialGain

/-! The shifted determinant and the power limits give conflicting growth rates
if the limiting self-adjoint operator is a scalar. -/

noncomputable section

open OAI.Invariant233 HaagerupSchultz Filter
open scoped HaagerupSchultz ENNReal Topology

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- A lower bound on the determinant of every scalar translate rules out
a scalar strong limit. The comparison uses the polynomials `1+Xⁿ`. -/
theorem normalizedLogPower_limit_nonscalar (τ : TracialState M) (Ω : H)
    (hΩ : ‖Ω‖ = 1) (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    (B : M) (hB : IsUnit B)
    (hpowers : ∀ n : ℕ, fugledeKadisonDeterminant τ (B^n) = 1)
    {R : ℝ} (hR : 0 < R) (hlower : ∀ z : ℂ, ENNReal.ofReal (max R ‖1-z‖) ≤
      fugledeKadisonDeterminant τ (B - algebraMap ℂ M z))
    (L : H →L[ℂ] H) (hconv : Tendsto (fun n => normalizedLogPower (B : H →L[ℂ] H) n Ω)
      atTop (𝓝 (L Ω))) : ∀ c : ℝ, L ≠ algebraMap ℝ _ c := by
  let : Nontrivial M := nontrivial_of_tracialState τ
  have hU := hB.map M.toStarSubalgebra.subtype
  have h1 : 1 ≤ fugledeKadisonDeterminant τ 1 := by simpa only [pow_zero] using (hpowers 0).ge
  have hg := polynomial_determinant_exponential_gain (fugledeKadisonDeterminant τ) h1
    (determinant_mul_ge τ) B hR hlower
  intro c he
  have hc : Tendsto (fun n => normalizedLogPower (B : H →L[ℂ] H) n Ω) atTop (𝓝 (c • Ω)) := by
    simpa only [he, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] using hconv
  obtain ⟨_, hzero⟩ := normalizedLogPower_scalar_vacuum τ Ω hτ B hB (fun n _ => hpowers n) hc
  apply not_eventually_subexponential (u := fun n : ℕ => fugledeKadisonDeterminant τ (B^n + 1)) hg
  intro δ hδ
  simpa only [add_comm (B ^ _) 1] using eventually_determinant_one_add_pow_le τ Ω hΩ hτ B hU hzero hδ

end BishopOperators

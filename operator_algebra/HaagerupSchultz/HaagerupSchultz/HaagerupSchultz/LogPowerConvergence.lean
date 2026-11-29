import HaagerupSchultz.LogPowerLimit
import HaagerupSchultz.DiskDimensionDisplacement

/-! Strong convergence of the normalized logarithms of powers in a concrete
von Neumann algebra carrying a faithful tracial vector. -/

open Filter OAI.Invariant233
open scoped Topology HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- The Gram displacement estimate and the faithful tracial vector give the
strong logarithmic growth limit of an invertible element of the algebra. -/
theorem normalizedLogPower_strong_convergence {M : VonNeumannAlgebra H} {B : H →L[ℂ] H}
    (hBM : B ∈ M) (hB : IsUnit B) (Ω : H) (hΩ : IsFaithfulTracialVector M Ω)
    (τ : TracialState M) (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω)) :
    ∃ L : H →L[ℂ] H, L ∈ M ∧ IsSelfAdjoint L ∧
      (∀ x, Tendsto (fun n => normalizedLogPower B n x) atTop (𝓝 (L x))) ∧
      ∃ C : ℝ, ∀ n, ‖normalizedLogPower B n‖ ≤ C :=
  exists_strongLimit_normalizedLogPower hBM hB Ω hΩ
    (norm_logGram_pow_add_sub_le τ Ω hτ hBM hB)

end HaagerupSchultz

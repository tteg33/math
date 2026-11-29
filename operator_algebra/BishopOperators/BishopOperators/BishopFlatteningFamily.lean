import BishopOperators.BishopApproxSimilarity

/-! A fixed family of similarities realizing the normal approximation of the Bishop lift. -/

noncomputable section

open Filter OAI.Invariant233
open scoped Topology HaagerupSchultz

namespace BishopOperators

/-- A fixed choice of the transfer units in the irrational normal approximation. -/
def bishopFlatteningUnit (θ : ℝ) (hθ : Irrational θ) :
    ℕ → (rotationAlgebra (θ : UnitAddCircle))ˣ :=
  (bishop_approx_normal_similarity θ hθ).choose

/-- The simultaneously conjugated Bishop lift in the same rotation algebra. -/
def flattenedBishop (θ : ℝ) (hθ : Irrational θ) (j : ℕ) :
    rotationAlgebra (θ : UnitAddCircle) :=
  ↑(bishopFlatteningUnit θ hθ j)⁻¹ * (⟨_, phaseLift_bishop_mem (θ : UnitAddCircle)⟩ :
    rotationAlgebra (θ : UnitAddCircle)) * ↑(bishopFlatteningUnit θ hθ j)

/-- The scaled rotation operator obtained in the limit. -/
def normalBishopLift (a : UnitAddCircle) : PhaseOperator :=
  (Real.exp (-1) : ℂ) • phaseLift (rotate a) phaseCoordinate

/-- The normal limit as an element of the same von Neumann algebra. -/
def normalBishopElement (a : UnitAddCircle) : rotationAlgebra a :=
  (Real.exp (-1) : ℂ) • (⟨_, phaseLift_rotate_mem a⟩ : rotationAlgebra a)

theorem normalBishopElement_val (a : UnitAddCircle) :
    (normalBishopElement a : PhaseOperator) = normalBishopLift a := rfl

theorem bishopFlattening_spec (θ : ℝ) (hθ : Irrational θ) :
    (∀ j, ‖(flattenedBishop θ hθ j : PhaseOperator)‖ ≤ 1) ∧
    (∀ v, Tendsto (fun j => (flattenedBishop θ hθ j : PhaseOperator) v) atTop
      (𝓝 (normalBishopLift (θ : UnitAddCircle) v))) ∧
    ∀ v, Tendsto (fun j => star (flattenedBishop θ hθ j : PhaseOperator) v) atTop
      (𝓝 (star (normalBishopLift (θ : UnitAddCircle)) v)) :=
  (bishop_approx_normal_similarity θ hθ).choose_spec

end BishopOperators

import BishopOperators.BrownRadialBlocks
import BishopOperators.BishopFlatteningFamily
import BishopOperators.BishopNormalDeterminant
import BishopOperators.BrownRotationConcrete

/-! Both padded Bishop corners have the determinant of their normal models
at every translate when their radial projections converge in the strong
operator topology. All determinant and similarity hypotheses are discharged
for the fixed flattening family. -/

noncomputable section

open Filter HaagerupSchultz OAI.Invariant233
open scoped Topology NNReal ENNReal

namespace BishopOperators

private theorem bishop_flattening_strongStar (θ : ℝ) (hθ : Irrational θ) :
    BoundedStrongStarLimit (flattenedBishop θ hθ) (normalBishopElement (θ : UnitAddCircle)) := by
  obtain ⟨hb,hc,hs⟩ := bishopFlattening_spec θ hθ
  exact ⟨hc, hs, 1, hb⟩

private theorem bishop_flattening_conjugation (θ : ℝ) (hθ : Irrational θ) (j : ℕ) :
    let a : UnitAddCircle := θ
    let T : rotationAlgebra a := ⟨_,phaseLift_bishop_mem a⟩
    let U := (bishopFlatteningUnit θ hθ j)⁻¹
    (U : rotationAlgebra a)*T*(↑(U⁻¹):rotationAlgebra a) = flattenedBishop θ hθ j := by
  simp only [inv_inv]
  rfl

set_option maxHeartbeats 1000000 in
/-- Pad either diagonal block by a nonzero scalar. The limiting normal
operator computes its determinant for all scalar translates and scales. -/
theorem bishop_paddedBlocks_of_radial_limit (θ : ℝ) (hθ : Irrational θ) (w : ℂ) (R : ℝ≥0)
    (hrad : ∀ v, Tendsto (fun j => (radialProjection (flattenedBishop θ hθ j).property w R :
      PhaseOperator) v) atTop (𝓝 ((radialProjection (normalBishopElement (θ : UnitAddCircle)).property w R :
      PhaseOperator) v))) (z d c : ℂ) (hd : d ≠ 0) (hc : c ≠ 0) :
    let a : UnitAddCircle := θ
    let T : rotationAlgebra a := ⟨_,phaseLift_bishop_mem a⟩
    let N := normalBishopElement a
    let p := radialProjection T.property w R
    let P := radialProjection N.property w R
    let A := d • (T-algebraMap ℂ _ z)
    let B := d • (N-algebraMap ℂ _ z)
    let τ := irrationalBishopTrace θ hθ
    fugledeKadisonDeterminant τ (p*A*p+c • (1-p)) = fugledeKadisonDeterminant τ (P*B*P+c • (1-P)) ∧
    fugledeKadisonDeterminant τ ((1-p)*A*(1-p)+c • p) =
      fugledeKadisonDeterminant τ ((1-P)*B*(1-P)+c • P) := by
  let : Nontrivial LiftedClassicalSpace := (irrational_rotation_factor θ hθ).1.1
  let a : UnitAddCircle := θ
  let T : rotationAlgebra a := ⟨_,phaseLift_bishop_mem a⟩
  let N := normalBishopElement a
  let τ := irrationalBishopTrace θ hθ
  have hτ (Y : rotationAlgebra a) : τ Y = vectorTrace phaseVacuum Y := rfl
  have hN : fugledeKadisonDeterminant τ (N-algebraMap ℂ _ z) =
      ENNReal.ofReal (max (Real.exp (-1)) ‖z‖) :=
    normal_shifted_determinant a τ hτ (Real.exp_pos _) z
  exact paddedRadialBlocks_of_similarity_limit τ phaseVacuum hτ T N
    (fun j => (bishopFlatteningUnit θ hθ j)⁻¹) (flattenedBishop θ hθ)
    (bishop_flattening_conjugation θ hθ) (bishop_flattening_strongStar θ hθ)
    w R hrad z d c hd hc ((bishop_irrational_shifted_determinant θ hθ τ hτ z).trans hN.symm)
    (hN.trans_ne (ENNReal.ofReal_pos.mpr ((Real.exp_pos _).trans_le (le_max_left _ _))).ne')

set_option maxHeartbeats 1000000 in
/-- The similarity-conjugates of the padded quotient itself converge strongly-*
with a common norm bound. The same units work for every affine choice. -/
theorem bishop_quotientBlock_strongStar (θ : ℝ) (hθ : Irrational θ) (w : ℂ) (R : ℝ≥0)
    (hrad : ∀ v, Tendsto (fun j => (radialProjection (flattenedBishop θ hθ j).property w R :
      PhaseOperator) v) atTop (𝓝 ((radialProjection (normalBishopElement (θ : UnitAddCircle)).property w R :
      PhaseOperator) v))) (z d c : ℂ) :
    let a : UnitAddCircle := θ
    let T : rotationAlgebra a := ⟨_,phaseLift_bishop_mem a⟩
    let N := normalBishopElement a
    let p := radialProjection T.property w R
    let P := radialProjection N.property w R
    let A := d • (T-algebraMap ℂ _ z)
    let B := d • (N-algebraMap ℂ _ z)
    let D := fun j => radialBlockTransport T (bishopFlatteningUnit θ hθ j)⁻¹ w R
    BoundedStrongStarLimit (fun j => (D j : rotationAlgebra a)*((1-p)*A*(1-p)+c • p)*(↑((D j)⁻¹):rotationAlgebra a))
      ((1-P)*B*(1-P)+c • P) :=
  radialQuotient_conjugates_strongStar (⟨_,phaseLift_bishop_mem (θ : UnitAddCircle)⟩ : rotationAlgebra _)
    (normalBishopElement (θ : UnitAddCircle)) (fun j => (bishopFlatteningUnit θ hθ j)⁻¹)
    (flattenedBishop θ hθ) (bishop_flattening_conjugation θ hθ) (bishop_flattening_strongStar θ hθ)
    w R hrad z d c

end BishopOperators

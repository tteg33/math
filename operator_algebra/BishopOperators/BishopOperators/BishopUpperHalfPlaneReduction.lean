import BishopOperators.HalfPlaneReduction
import BishopOperators.BishopBlockLimits
import BishopOperators.BishopNormalLower
import BishopOperators.SoftplusVanishing
import BishopOperators.AngularUpperMass
import BishopOperators.BishopExteriorDisk

/-! The canonical upper-half-plane span is controlled by the complementary
compression of the fixed half-mass disk. Every closed disk in the upper
half-plane is strictly below the growth bound of the limiting normal quotient. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233
open scoped Topology NNReal ENNReal HaagerupSchultz

namespace BishopOperators

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

private def normalizedQuotient (Y : M) (w : ℂ) (R : ℝ≥0) (z : ℂ) (t : ℝ) : M :=
  let p := radialProjection Y.property w R
  (1-p)*((t:ℂ)⁻¹ • (Y-algebraMap ℂ _ z))*(1-p)+(1:ℂ) • p

private theorem diskSubspace_le_of_quotient_comparison (T N : M) (w : ℂ) (R : ℝ≥0)
    (τ : TracialState M) (Ω : H) (hτ : ∀ a : M, τ a = vectorTrace Ω a)
    (hf : IsFaithfulTracialVector M Ω) (D : ℕ → Mˣ)
    (hd : ∀ z t, 0 < t → fugledeKadisonDeterminant τ (normalizedQuotient T w R z t) =
      fugledeKadisonDeterminant τ (normalizedQuotient N w R z t))
    (hL : ∀ z t, BoundedStrongStarLimit (fun j => (D j:M)*(normalizedQuotient T w R z t)*(↑(D j)⁻¹:M))
      (normalizedQuotient N w R z t))
    (hG : ∀ (z : ℂ) t, 0 < t → t ≤ z.im → let Q : H →L[ℂ] H := normalizedQuotient N w R z t
      1 ≤ star Q * Q) :
    diskSubspace (T : H →L[ℂ] H) upperHalfPlane ≤
      radialSubmodule ((T:H →L[ℂ] H) - algebraMap ℂ _ w) R := by
  apply diskSubspace_upper_le_of_normalized_padded
  intro z r t ht hrt htz
  let A := normalizedQuotient T w R z t
  let B := normalizedQuotient N w R z t
  have h : BoundedStrongStarLimit (fun j => (D j:M)*A*(↑(D j)⁻¹:M)) B := hL z t
  obtain ⟨C,hC⟩ := h.bounded
  exact radialSubmodule_eq_bot_of_similar_expanding_limit τ Ω hτ (faithfulTracialVector_separating hf)
    A B D (hd z t ht) (hG z t ht htz) hC h.apply h.adjoint _ (normalizedRadius_lt_one r t ht hrt)

end

set_option maxHeartbeats 1200000 in
/-- Once the half-mass projections converge in the normal approximation,
every interior disk is contained in the original half-mass projection. -/
theorem bishop_diskSubspace_upper_le_of_halfProjection_limit (θ : ℝ) (hθ : Irrational θ)
    (hrad : ∀ v, Tendsto (fun j => (radialProjection (flattenedBishop θ hθ j).property (2*Complex.I)
      (normalHalfRadius (Real.exp (-1))) : PhaseOperator) v) atTop
      (𝓝 ((radialProjection (normalBishopElement (θ : UnitAddCircle)).property (2*Complex.I)
        (normalHalfRadius (Real.exp (-1))) : PhaseOperator) v))) :
    let T := phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate
    diskSubspace T upperHalfPlane ≤ radialSubmodule (T - algebraMap ℂ _ (2*Complex.I))
      (normalHalfRadius (Real.exp (-1))) := by
  let a : UnitAddCircle := θ
  let T : rotationAlgebra a := ⟨_,phaseLift_bishop_mem a⟩
  let N := normalBishopElement a
  let w := 2*Complex.I
  let R := normalHalfRadius (Real.exp (-1))
  let D := fun j => radialBlockTransport T (bishopFlatteningUnit θ hθ j)⁻¹ w R
  apply diskSubspace_le_of_quotient_comparison T N w R (irrationalBishopTrace θ hθ) phaseVacuum
    (fun _ => rfl) (irrational_rotation_factor θ hθ).2.2 D
  · intro z t ht
    exact (bishop_paddedBlocks_of_radial_limit θ hθ w R hrad z (t:ℂ)⁻¹ 1
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')) one_ne_zero).2
  · intro z t
    exact bishop_quotientBlock_strongStar θ hθ w R hrad z (t:ℂ)⁻¹ 1
  · intro z t ht htz
    exact normalBishop_radial_lowerGram a N rfl z t ht htz

/-- The two analytical estimates sandwich the actual disk-span projection
between the same scalar on both sides. -/
theorem bishop_upperHalfPlane_trace_of_halfProjection_limit (θ : ℝ) (hθ : Irrational θ)
    (hrad : ∀ v, Tendsto (fun j => (radialProjection (flattenedBishop θ hθ j).property (2*Complex.I)
      (normalHalfRadius (Real.exp (-1))) : PhaseOperator) v) atTop
      (𝓝 ((radialProjection (normalBishopElement (θ : UnitAddCircle)).property (2*Complex.I)
        (normalHalfRadius (Real.exp (-1))) : PhaseOperator) v))) :
    projectionTrace (irrationalBishopTrace θ hθ)
      (diskProjection (phaseLift_bishop_mem (θ : UnitAddCircle)) upperHalfPlane) = 1/2 := by
  let a : UnitAddCircle := θ
  let T : rotationAlgebra a := ⟨_, phaseLift_bishop_mem a⟩
  apply diskProjection_trace_eq_of_sandwich T _ phaseVacuum (fun _ => rfl) upperHalfPlane
    (2*Complex.I) (normalHalfRadius (Real.exp (-1)))
  · simpa only [angularProbability_upperHalfPlane _ (Real.exp_pos _)] using bishop_upper_mass_le θ hθ
  · simpa only [normalHalfRadius, show (2:ℝ)^2=4 by norm_num] using bishop_halfMassDisk_trace θ hθ
  · exact bishop_diskSubspace_upper_le_of_halfProjection_limit θ hθ hrad

end BishopOperators

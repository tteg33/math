import BishopOperators.BishopFlatteningFamily
import BishopOperators.BishopExteriorBound
import BishopOperators.BishopApproxEnergy
import HaagerupSchultz.NormalLogPower
import HaagerupSchultz.LogPowerSupport
import HaagerupSchultz.RadialCutConvergence

/-! Strong convergence of the prescribed radial projections under the Bishop
normal approximation when the exterior logarithmic energies agree. -/

noncomputable section

open Filter MeasureTheory OAI.Invariant233 HaagerupSchultz
open scoped Topology HaagerupSchultz

namespace BishopOperators

set_option maxHeartbeats 1400000 in
theorem bishop_flattened_radialProjection_tendsto (θ : ℝ) (hθ : Irrational θ)
    (z : ℂ) (hz : 1 < ‖z‖) (a : ℝ)
    (hspeed : ∀ L : PhaseOperator, IsSelfAdjoint L →
      (∀ x, Tendsto (fun n => normalizedLogPower (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate -
        z • (1 : PhaseOperator)) n x) atTop (𝓝 (L x))) →
      (∃ C : ℝ, ∀ n, ‖normalizedLogPower (phaseLift (bishop (θ : UnitAddCircle)) phaseCoordinate -
        z • (1 : PhaseOperator)) n‖ ≤ C) →
      ‖L phaseVacuum‖ ^ 2 = ‖normalizedLogPower (normalBishopLift (θ : UnitAddCircle) -
        z • (1 : PhaseOperator)) 1 phaseVacuum‖ ^ 2)
    (hno : vacuumSpectralMeasure phaseVacuum
      (normalizedLogPower (normalBishopLift (θ : UnitAddCircle) - z • (1 : PhaseOperator)) 1)
      (normalizedLogPower_selfAdjoint _ _) {a} = 0) :
    ∀ x, Tendsto (fun j => (radialAtLog ((flattenedBishop θ hθ j : PhaseOperator) -
      z • (1 : PhaseOperator)) a).starProjection x) atTop
      (𝓝 ((radialAtLog (normalBishopLift (θ : UnitAddCircle) - z • (1 : PhaseOperator)) a).starProjection x)) := by
  let α : UnitAddCircle := θ
  let M := rotationAlgebra α
  let T : M := ⟨_, phaseLift_bishop_mem α⟩
  let P (j : ℕ) := (flattenedBishop θ hθ j : PhaseOperator)
  let N := normalBishopLift α
  let S (j : ℕ) := P j - z • (1 : PhaseOperator)
  let V := N - z • (1 : PhaseOperator)
  let B : M := T - algebraMap ℂ M z
  let Ω := phaseVacuum
  let : Nontrivial LiftedClassicalSpace := (irrational_rotation_factor θ hθ).1.1
  have hΩ : IsFaithfulTracialVector M Ω := (irrational_rotation_factor θ hθ).2.2
  let τ := rotationTrace α hΩ
  have hτ (c : M) : τ c = inner ℂ Ω ((c : PhaseOperator) Ω) := rfl
  obtain ⟨hp, ht, hstar⟩ := bishopFlattening_spec θ hθ
  have hn : ‖N‖ ≤ 1 := by
    rw [show ‖N‖ = _ from norm_smul _ _, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      CStarRing.norm_of_mem_unitary (phaseLift_rotate_unitary_ambient α), mul_one]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hzM : z • (1 : PhaseOperator) ∈ M := M.toStarSubalgebra.smul_mem M.one_mem z
  have hSM (j : ℕ) : S j ∈ M := M.sub_mem (flattenedBishop θ hθ j).property hzM
  have hVM : V ∈ M := M.sub_mem (M.toStarSubalgebra.smul_mem (phaseLift_rotate_mem α) _) hzM
  have hS (j : ℕ) : IsUnit (S j) := exterior_sub_isUnit (hp j) z hz
  have hV : IsUnit V := exterior_sub_isUnit hn z hz
  have hB : IsUnit (B : PhaseOperator) := by
    have hu : IsUnit (-(algebraMap ℂ M z - T)) := (bishop_exterior_unit θ hθ z hz).neg
    rw [neg_sub] at hu
    exact hu.map M.toStarSubalgebra.subtype
  obtain ⟨L₀, _, hL₀, hconv₀, hC₀⟩ :=
    normalizedLogPower_strong_convergence B.property hB Ω hΩ τ hτ
  have hnorm₀ := hspeed L₀ hL₀ hconv₀ hC₀
  choose L hLM hL hseq hBound using fun j =>
    normalizedLogPower_strong_convergence (hSM j) (hS j) Ω hΩ τ hτ
  let W := normalizedLogPower V 1
  have hnormal : IsStarNormal V := by
    let : IsStarNormal (phaseLift (rotate α) phaseCoordinate) :=
      isStarNormal_of_mem_unitary (phaseLift_rotate_unitary_ambient α)
    let : IsStarNormal N := by
      dsimp only [N, normalBishopLift]; infer_instance
    have hu : Commute N (star (z • (1 : PhaseOperator))) := by
      rw [star_smul, star_one]
      exact (Commute.one_right _).smul_right _
    change IsStarNormal (normalBishopLift α - z • (1 : PhaseOperator))
    exact hu.isStarNormal_sub
  have hWt : ∀ x, Tendsto (fun n => normalizedLogPower V n x) atTop (𝓝 (W x)) := by
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [normalizedLogPower_normal_eq_one hnormal hV hn]
  have hstep : Tendsto (fun j => normalizedLogPower (S j) 1 Ω) atTop (𝓝 (W Ω)) :=
    logPower_one_translate_tendsto hp hn ht hstar z hz Ω
  have same (j : ℕ) : ‖L j Ω‖ ^ 2 = ‖W Ω‖ ^ 2 := by
    let c := (bishopFlatteningUnit θ hθ j).val
    let d := (bishopFlatteningUnit θ hθ j).inv
    have hcd : c*d = 1 := (bishopFlatteningUnit θ hθ j).val_inv
    have hdc : d*c = 1 := (bishopFlatteningUnit θ hθ j).inv_val
    have he : d * B * c = (flattenedBishop θ hθ j) - algebraMap ℂ M z := by
      simp only [B, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm,
        mul_one, smul_mul_assoc, hdc]; rfl
    have hvc : (d : PhaseOperator)*(B : PhaseOperator)*(c : PhaseOperator) = S j :=
      congrArg Subtype.val he
    have eqv := norm_drift_similar_eq τ Ω hτ B.property hB d.property c.property
      (congrArg Subtype.val hdc) (congrArg Subtype.val hcd) (hconv₀ Ω)
      (by rw [hvc]; exact hseq j Ω)
    exact (congrArg (fun t : ℝ => t^2) eqv).trans hnorm₀
  have hv := logarithmic_velocities_tendsto_on_vector S (fun j => L j Ω) hSM hS Ω τ hτ (fun j => hseq j Ω) hstep
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (same j).symm))
  let K := Real.log (max 1 (max (‖z‖ + 1) (‖z‖ - 1)⁻¹))
  have hK (j : ℕ) : ‖L j‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.log_nonneg (le_max_left _ _))
    intro x
    apply le_of_tendsto' (hseq j x).norm
    intro n
    exact (normalizedLogPower (S j) n).le_of_opNorm_le (norm_logPower_exterior_sub (hp j) z hz n) x
  have hwM : W ∈ M := normalizedLogPower_mem hVM 1
  have hstrong := hΩ.strong_tendsto_of_bounded hLM hwM hv (Eventually.of_forall hK)
  exact radialAtLog_projection_tendsto_strong S L hSM hVM hS hL hseq hBound hV
    (normalizedLogPower_selfAdjoint _ _) hWt (norm_logPower_exterior_sub hn z hz) hstrong hK Ω hΩ a hno

end BishopOperators

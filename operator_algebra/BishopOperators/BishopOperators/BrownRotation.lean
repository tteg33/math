import BishopOperators.ClassicalApplication

/-!
# A translated disk of intermediate Brown mass for the Bishop lift

The half-space argument needs one disk of strictly intermediate mass. Radiality
of the potential and positivity at zero rule out every point mass, which already
gives such a disk without invoking uniqueness of logarithmic potentials.
-/

noncomputable section

open Filter MeasureTheory HaagerupSchultz OAI.Invariant233
open scoped ENNReal NNReal Topology HaagerupSchultz

namespace BishopOperators

/-- The regularized potential of a point mass is its distance from the center.
The scalar infimum argument follows the pinned openai/math
Spectral/Spectral.lean, Apache 2.0. -/
theorem potentialAt_dirac (a z : ℂ) :
    potentialAt (Measure.dirac a) z = ENNReal.ofReal ‖a - z‖ := by
  simp only [potentialAt, integral_dirac]
  have hsqrt (ε : {r : ℝ // 0 < r}) :
      Real.exp (Real.log (‖a - z‖ ^ 2 + ε.val) / 2) =
        Real.sqrt (‖a - z‖ ^ 2 + ε.val) := by
    have hp := add_pos_of_nonneg_of_pos (sq_nonneg ‖a - z‖) ε.property
    rw [← Real.log_sqrt hp.le, Real.exp_log (Real.sqrt_pos.mpr hp)]
  simp_rw [hsqrt]
  apply le_antisymm
  · have hlim : Tendsto (fun n : ℕ => ‖a - z‖ ^ 2 + 1 / ((n : ℝ) + 1))
        atTop (𝓝 (‖a - z‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    apply ge_of_tendsto' h
    intro n
    exact iInf_le (fun ε : {r : ℝ // 0 < r} =>
      ENNReal.ofReal (Real.sqrt (‖a - z‖ ^ 2 + ε.val))) ⟨1 / ((n : ℝ) + 1), by positivity⟩
  · apply le_iInf
    intro ε
    apply ENNReal.ofReal_le_ofReal
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right ε.property.le))

/-- Two properties of the potential already exclude singleton support. -/
theorem support_nontrivial_of_even_positive_potential (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (heven : ∀ z, potentialAt μ (-z) = potentialAt μ z)
    (hpos : 0 < potentialAt μ 0) : μ.support.Nontrivial := by
  by_contra h
  have hsub := Set.not_nontrivial_iff.mp h
  obtain ⟨a, ha⟩ := Measure.nonempty_support (NeZero.ne μ)
  have hae : (id : ℂ → ℂ) =ᵐ[μ] (fun _ => a) := by
    filter_upwards [μ.support_mem_ae] with w hw
    exact hsub hw ha
  have hdirac : μ = Measure.dirac a := by
    simpa [Measure.map_const] using Measure.map_congr hae
  subst μ
  have hneg := heven a
  simp only [potentialAt_dirac, sub_self, norm_zero, ENNReal.ofReal_zero,
    ENNReal.ofReal_eq_zero, norm_le_zero_iff, sub_eq_zero] at hneg
  have ha0 : a = 0 := by linear_combination hneg / 2
  rw [ha0, potentialAt_dirac] at hpos
  simp only [sub_self, norm_zero, ENNReal.ofReal_zero, lt_self_iff_false] at hpos

/-- Disjoint neighborhoods of two support points give a disk of positive mass
whose complement also has positive mass. -/
theorem exists_disk_of_nontrivial_support (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hs : μ.support.Nontrivial) :
    ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ 0 < μ (Metric.closedBall z (r : ℝ)) ∧
      μ (Metric.closedBall z (r : ℝ)) < 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := hs
  have hd := dist_pos.mpr hab
  let r : ℝ≥0 := ⟨dist a b / 2, (half_pos hd).le⟩
  have hr : 0 < (r : ℝ) := half_pos hd
  refine ⟨a, r, hr, (Measure.mem_support_iff_forall _).mp ha _ (Metric.closedBall_mem_nhds _ hr), ?_⟩
  have hb' : b ∈ (Metric.closedBall a (r : ℝ))ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm b a]
    exact half_lt_self hd
  have hc := (Measure.mem_support_iff_forall _).mp hb _
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hb')
  rw [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top _ _), measure_univ] at hc
  exact tsub_pos_iff_lt.mp hc

/-- The vacuum trace and its antipodal gauge force at least two support points
in every Brown measure of the lifted classical Bishop operator. -/
theorem bishop_brown_nontrivial_support (α : UnitAddCircle)
    (τ : TracialState (rotationAlgebra α)) (μ : Measure ℂ)
    (hv : ∀ A : rotationAlgebra α, τ A = vectorTrace phaseVacuum A)
    (hμ : IsBrownMeasure τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ) :
    μ.support.Nontrivial := by
  let : IsProbabilityMeasure μ := hμ.1
  apply support_nontrivial_of_even_positive_potential μ
  · intro z
    simpa only [neg_one_mul] using
      radialPotential_of_tracial_gauge τ _ μ hμ (bishop_tracial_gauge α τ hv) (-1) (by simp) z
  · have hz := hμ.2.2 0
    simp only [map_zero, sub_zero] at hz
    change 0 < logarithmicPotentialDeterminant μ 0
    rw [← hz]
    exact bishop_positive_determinant_of_vacuum α τ fun g => hv _

/-- Every Brown measure of the canonical Bishop lift admits an intermediate
disk. This uses only the vacuum trace, the concrete gauge action, and the
strictly positive determinant at the origin. -/
theorem bishop_brown_intermediate_disk (α : UnitAddCircle)
    (τ : TracialState (rotationAlgebra α)) (μ : Measure ℂ)
    (hv : ∀ A : rotationAlgebra α, τ A = vectorTrace phaseVacuum A)
    (hμ : IsBrownMeasure τ (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ) :
    ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ 0 < μ (Metric.closedBall z (r : ℝ)) ∧
      μ (Metric.closedBall z (r : ℝ)) < 1 := by
  let : IsProbabilityMeasure μ := hμ.1
  exact exists_disk_of_nontrivial_support μ (bishop_brown_nontrivial_support α τ μ hv hμ)

/-- A single radial projection whose normalized trace lies strictly between
zero and one yields a hyperinvariant half-space for the original Bishop operator. -/
theorem bishop_halfSpace_of_radialProjection_intermediate (α : UnitAddCircle)
    (hmodel : IsTypeII1FactorWithVector (rotationAlgebra α) phaseVacuum)
    (z : ℂ) (r : ℝ≥0)
    (hpos : 0 < projectionTrace (rotationTrace α hmodel.2.2)
      (radialProjection (phaseLift_bishop_mem α) z r))
    (hlt : projectionTrace (rotationTrace α hmodel.2.2)
      (radialProjection (phaseLift_bishop_mem α) z r) < 1) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  let P := radialProjection (phaseLift_bishop_mem α) z r
  have hp : IsStarProjection (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) := isStarProjection_starProjection
  have h0 : (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) ≠ 0 := by
    intro h
    have heq : P = 0 := Subtype.ext h
    exact hpos.ne' ((congrArg (projectionTrace _) heq).trans (projectionTrace_zero _))
  have h1 : (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace) ≠ 1 := by
    intro h
    have heq : P = 1 := Subtype.ext h
    exact hlt.ne ((congrArg (projectionTrace _) heq).trans (projectionTrace_one _))
  have hi : Hyperinvariant (phaseLift (bishop α) phaseCoordinate) (P : LiftedClassicalSpace →L[ℂ] LiftedClassicalSpace).range := by
    change Hyperinvariant _ (radialSubmodule _ r).starProjection.range
    rw [Submodule.range_starProjection]
    exact radialSubmodule_hyperinvariant _ z r
  have hcentre : Phase.ScalarCentre (rotationAlgebra α) := by
    intro A hA hAc
    apply hmodel.1.2 A hA
    intro B hB
    exact (show Commute B A from VonNeumannAlgebra.mem_commutant_iff.mp hAc B hB).symm
  obtain ⟨F, _, hF⟩ := diffuse_phase_descent classicalBasis (bishop α) phaseCoordinate
    (rotationAlgebra α) hcentre hmodel.2.1 (phaseDiagonal_mem_commutant α) P.property hp h0 h1 hi
  obtain ⟨x, _, hc, hd, hdc, hx⟩ := hF.exists
  exact ⟨(F x).range, hc, hd, hdc, hx⟩

/-- The dimension formula on translated disks suffices for a half-space. Here
the choice of disk does not use any uniqueness or symmetry theorem for measures. -/
theorem bishop_halfSpace_of_model_and_translated_disk_traces (α : UnitAddCircle)
    (hmodel : IsTypeII1FactorWithVector (rotationAlgebra α) phaseVacuum)
    (μ : Measure ℂ)
    (hμ : IsBrownMeasure (rotationTrace α hmodel.2.2)
      (⟨_, phaseLift_bishop_mem α⟩ : rotationAlgebra α) μ)
    (hdisks : ∀ (z : ℂ) (r : ℝ≥0), 0 < r →
      0 < μ (Metric.closedBall z (r : ℝ)) → μ (Metric.closedBall z (r : ℝ)) < 1 →
      projectionTrace (rotationTrace α hmodel.2.2) (radialProjection (phaseLift_bishop_mem α) z r) =
        μ (Metric.closedBall z (r : ℝ))) :
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧ Hyperinvariant (bishop α) K := by
  let τ := rotationTrace α hmodel.2.2
  obtain ⟨z, r, hr, hpos, hlt⟩ := bishop_brown_intermediate_disk α τ μ (fun _ => rfl) hμ
  have htrace := hdisks z r hr hpos hlt
  exact bishop_halfSpace_of_radialProjection_intermediate α hmodel z r
    (htrace.symm ▸ hpos) (htrace.symm ▸ hlt)

end BishopOperators

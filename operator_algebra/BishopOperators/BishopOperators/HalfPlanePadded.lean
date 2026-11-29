import BishopOperators.HalfPlaneRadialSimilarity

/-! Control of the canonical upper-half-plane disk span by a fixed radial
projection via its complementary diagonal compression. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233
open scoped Topology NNReal ENNReal HaagerupSchultz

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- If the padded quotient has no vectors of the indicated growth rate, the
whole radial space lies in the original fixed radial projection. -/
theorem radial_le_of_padded_quotient_zero (T : M) (w z pad : ℂ) (R r : ℝ≥0)
    (hzero : let p := radialProjection T.property w R
      radialSubmodule (((1-p)*(T-algebraMap ℂ M z)*(1-p) + pad • p : M) : H →L[ℂ] H) r = ⊥) :
    radialSubmodule ((T : H →L[ℂ] H) - algebraMap ℂ _ z) r ≤
      radialSubmodule ((T : H →L[ℂ] H) - algebraMap ℂ _ w) R := by
  let p := radialProjection T.property w R
  let q := 1-p
  let A : M := T-algebraMap ℂ M z
  let B := q*A*q + pad • p
  have hp : IsIdempotentElem p := Subtype.ext (isStarProjection_starProjection.isIdempotentElem.eq)
  have hfix : p*(T*p) = T*p := radialProjection_intertwining_relation T T T rfl w R
  have hAp : p*(A*p) = A*p := by
    simp only [A, sub_mul, mul_sub, hfix, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm, hp.eq]
  have hqAp : q*A*p = 0 := by change (1-p)*A*p = 0; rw [mul_assoc, sub_mul, one_mul, hAp, sub_self]
  have hqA : q*A*q = q*A := by change q*A*(1-p) = _; rw [mul_sub, mul_one, hqAp, sub_zero]
  have hpq : p*q = 0 := by change p*(1-p) = 0; rw [mul_sub, mul_one, hp.eq, sub_self]
  have hinter : q*A = B*q := by
    dsimp only [B]
    rw [add_mul, hqA, hqA, smul_mul_assoc, hpq, smul_zero, add_zero]
  have hint (u : H) : (q:H →L[ℂ] H) (((T : H →L[ℂ] H) - algebraMap ℂ _ z) u) =
      (B:H →L[ℂ] H) ((q:H →L[ℂ] H) u) := by
    have hu : (q:H →L[ℂ] H) ((A:H →L[ℂ] H) u) = (B:H →L[ℂ] H) ((q:H →L[ℂ] H) u) :=
      congrArg (fun W : M => (W : H →L[ℂ] H) u) hinter
    simpa [A, Algebra.algebraMap_eq_smul_one] using hu
  intro x hx
  have hqmem : (q:H →L[ℂ] H) x ∈ radialSubmodule (B:H →L[ℂ] H) r :=
    mapsTo_radialVectors_of_intertwiner _ _ _ hint r hx
  change radialSubmodule (B:H →L[ℂ] H) r = ⊥ at hzero
  rw [hzero] at hqmem
  have hpx : x - (p:H →L[ℂ] H) x = 0 := hqmem
  rw [sub_eq_zero.mp hpx]
  exact (radialSubmodule ((T : H →L[ℂ] H) - algebraMap ℂ _ w) R).starProjection_apply_mem x

/-- Individual quotient tests bound the actual closed disk span. -/
theorem diskSubspace_le_of_padded_quotients_zero (T : M) (U : Set ℂ) (w : ℂ) (R : ℝ≥0)
    (hzero : ∀ (z : ℂ) (r : ℝ≥0), 0 < r → Metric.closedBall z (r : ℝ) ⊆ U →
      ∃ pad : ℂ, let p := radialProjection T.property w R
        radialSubmodule (((1-p)*(T-algebraMap ℂ M z)*(1-p) + pad • p : M) : H →L[ℂ] H) r = ⊥) :
    diskSubspace (T:H →L[ℂ] H) U ≤ radialSubmodule ((T:H →L[ℂ] H)-algebraMap ℂ _ w) R := by
  apply Submodule.topologicalClosure_minimal _ _ (radialVectors_isClosed _ _)
  apply Submodule.span_le.mpr
  rintro v ⟨z, r, hr, hD, hv⟩
  obtain ⟨pad, hz⟩ := hzero z r hr hD
  exact radial_le_of_padded_quotient_zero T w z pad R r hz hv

/-- The upper mass follows from lower bounds on the exhaustion and a matching
upper bound on the trace of a single projection containing the entire disk span. -/
theorem diskProjection_trace_upper_of_fixed_radial (T : M) (τ : TracialState M) (Ω : H)
    (hτ : ∀ A : M, τ A = inner ℂ Ω ((A : H →L[ℂ] H) Ω)) (μ : Measure ℂ) (w : ℂ) (R : ℝ≥0)
    (hdisk : ∀ n, projectionTrace τ (radialProjection T.property (exhaustionCenter n) (exhaustionRadius n)) =
      μ (Metric.closedBall (exhaustionCenter n) (exhaustionRadius n : ℝ)))
    (hfix : projectionTrace τ (radialProjection T.property w R) ≤ μ upperHalfPlane)
    (hle : diskSubspace (T:H →L[ℂ] H) upperHalfPlane ≤
      radialSubmodule ((T:H →L[ℂ] H)-algebraMap ℂ _ w) R) :
    projectionTrace τ (diskProjection T.property upperHalfPlane) = μ upperHalfPlane := by
  apply le_antisymm _ (upper_mass_le_diskProjection_trace T.property τ Ω hτ μ hdisk)
  apply le_trans _ hfix
  apply ENNReal.ofReal_le_ofReal
  rw [hτ, hτ]
  have h := (ContinuousLinearMap.le_def.mp
    (Submodule.starProjection_le_starProjection_iff.mpr hle)).re_inner_nonneg_right Ω
  simp only [sub_apply, inner_sub_right] at h
  exact sub_nonneg.mp h

end BishopOperators

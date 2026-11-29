import BishopOperators.HalfPlaneBlockSimilarity
import BishopOperators.BrownRotationProduct

/-! Tracial mass and padded quotient determinants of the actual orthogonal
radial projections are invariant under a bounded similarity inside the algebra. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233
open scoped Topology NNReal ENNReal HaagerupSchultz

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Intertwining transports each radial range into the new radial range. -/
theorem radialProjection_intertwining_relation (T B q : M) (hq : q*T = B*q) (z : ℂ) (r : ℝ≥0) :
    radialProjection B.property z r * (q * radialProjection T.property z r) =
      q * radialProjection T.property z r := by
  have h (v : H) : (q : H →L[ℂ] H) ((T : H →L[ℂ] H) v) =
      (B : H →L[ℂ] H) ((q : H →L[ℂ] H) v) :=
    congrArg (fun A : M => (A : H →L[ℂ] H) v) hq
  have hs (v : H) : (q : H →L[ℂ] H) (((T : H →L[ℂ] H) - algebraMap ℂ _ z) v) =
      ((B : H →L[ℂ] H) - algebraMap ℂ _ z) ((q : H →L[ℂ] H) v) := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, h]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.starProjection_eq_self_iff.mpr
  apply mapsTo_radialVectors_of_intertwiner _ _ _ hs r
  exact (radialSubmodule ((T : H →L[ℂ] H) - algebraMap ℂ _ z) r).starProjection_apply_mem x

/-- Identities for the two orthogonal radial projections and both directions
of an invertible similarity. -/
theorem radialProjection_similarity_relations (T : M) (c : Mˣ) (z : ℂ) (r : ℝ≥0) :
    let B : M := (c:M)*T*(↑(c⁻¹):M)
    let p := radialProjection T.property z r
    let p' := radialProjection B.property z r
    p' * ((c:M)*p) = (c:M)*p ∧ p*((↑(c⁻¹):M)*p') = (↑(c⁻¹):M)*p' := by
  let B : M := (c:M)*T*(↑(c⁻¹):M)
  have hc : (c:M)*T = B*(c:M) := by dsimp [B]; rw [mul_assoc ((c:M)*T), Units.inv_mul, mul_one]
  have hd : (↑(c⁻¹):M)*B = T*(↑(c⁻¹):M) := by dsimp [B]; rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨radialProjection_intertwining_relation T B c hc z r,
    radialProjection_intertwining_relation B T (↑(c⁻¹):M) hd z r⟩

/-- A bounded similarity in the finite algebra preserves the trace of the
orthogonal projection onto the true translated radial subspace. -/
theorem radialProjection_trace_similarity (τ : TracialState M) (T : M) (c : Mˣ) (z : ℂ) (r : ℝ≥0) :
    let B : M := (c:M)*T*(↑(c⁻¹):M)
    τ (radialProjection B.property z r) = τ (radialProjection T.property z r) := by
  let B : M := (c:M)*T*(↑(c⁻¹):M)
  let p := radialProjection T.property z r
  let p' := radialProjection B.property z r
  let E := (c:M)*p*(↑(c⁻¹):M)
  obtain ⟨hc, hd⟩ := radialProjection_similarity_relations T c z r
  change p' * ((c:M)*p) = (c:M)*p at hc
  change p*((↑(c⁻¹):M)*p') = (↑(c⁻¹):M)*p' at hd
  have h₁ : p'*E = E := by dsimp [E]; rw [← mul_assoc, hc]
  have h₂ : E*p' = p' := by
    change (c:M)*p*(↑(c⁻¹):M)*p' = _
    rw [mul_assoc ((c:M)*p), mul_assoc (c:M), hd, ← mul_assoc, Units.mul_inv, one_mul]
  change τ p' = τ p
  calc
    τ p' = τ (E*p') := congrArg τ h₂.symm
    _ = τ (p'*E) := τ.tracial _ _
    _ = τ E := congrArg τ h₁
    _ = τ p := by dsimp [E]; rw [τ.tracial _ (↑(c⁻¹):M), ← mul_assoc, Units.inv_mul, one_mul]

end BishopOperators

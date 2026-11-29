import BishopOperators.HalfPlaneRadialSimilarity
import BishopOperators.BrownRotationExterior

/-! Simultaneous exact conjugation of both padded diagonal blocks of a
translated operator at one of its radial projections. -/

noncomputable section

open HaagerupSchultz OAI.Invariant233
open scoped NNReal ENNReal

namespace BishopOperators

section Ring

variable {A : Type*} [Ring A] {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 A]

/-- Equality in the full algebra for the invariant diagonal block, with
arbitrary scalar padding on its complementary block. -/
theorem blockTransportUnit_restriction (c : Aˣ) {p p' : A} (hp : IsIdempotentElem p)
    (hp' : IsIdempotentElem p') (hc : p' * ((c:A)*p) = (c:A)*p)
    (hd : p * ((↑(c⁻¹):A)*p') = (↑(c⁻¹):A)*p')
    (T : A) (hT : p*(T*p) = T*p) (k : 𝕜) :
    let U := blockTransportUnit c hp hp' hc hd
    (U:A) * (p*T*p + k • (1-p)) * (↑(U⁻¹):A) =
      p'*((c:A)*T*(↑(c⁻¹):A))*p' + k • (1-p') := by
  let C : A := c
  let D : A := ↑(c⁻¹)
  let U := blockTransportUnit c hp hp' hc hd
  have hUp : (U:A)*p = C*p := by
    change (C*p+(1-p')*C)*p = C*p
    rw [add_mul, mul_assoc C, hp.eq, mul_assoc (1-p'), sub_mul, one_mul, hc, sub_self, add_zero]
  have hpU : p'*(U:A) = C*p := by
    change p'*(C*p+(1-p')*C) = C*p
    rw [mul_add, hc, ← mul_assoc p', mul_sub, mul_one, hp'.eq, sub_self, zero_mul, add_zero]
  have hUq : (U:A)*(1-p) = (1-p')*(U:A) := by rw [mul_sub, mul_one, sub_mul, one_mul, hUp, hpU]
  have hCTp : p'*(C*(T*p)) = C*(T*p) := by
    calc
      _ = p'*(C*(p*(T*p))) := by rw [hT]
      _ = (p'*(C*p))*(T*p) := by noncomm_ring
      _ = C*(T*p) := by rw [hc, mul_assoc, hT]
  have hdc : D*C = 1 := Units.inv_mul c
  have hb : (U:A)*(p*T*p) = (p'*(C*T*D)*p')*(U:A) := by
    calc
      _ = ((U:A)*p)*(T*p) := by noncomm_ring
      _ = C*(T*p) := by rw [hUp, mul_assoc, hT]
      _ = p'*(C*(T*p)) := hCTp.symm
      _ = (p'*(C*T*D))*(C*p) := by simp only [mul_assoc, ← mul_assoc D C p, hdc, one_mul]
      _ = (p'*(C*T*D)*p')*(U:A) := by rw [← hpU, mul_assoc (p'*(C*T*D))]
  change (U:A)*(p*T*p+k • (1-p))*(↑(U⁻¹):A) = p'*(C*T*D)*p' + k • (1-p')
  rw [mul_add, hb, mul_smul_comm, hUq, ← smul_mul_assoc, ← add_mul, mul_assoc, Units.mul_inv, mul_one]

end Ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- The same conjugating unit works for all translates, scalar multiples,
and complementary scalar paddings at a fixed radial projection. -/
def radialBlockTransport (T : M) (c : Mˣ) (w : ℂ) (R : ℝ≥0) : Mˣ :=
  blockTransportUnit c
    (Subtype.ext (isStarProjection_starProjection.isIdempotentElem.eq))
    (Subtype.ext (isStarProjection_starProjection.isIdempotentElem.eq))
    (radialProjection_similarity_relations T c w R).1 (radialProjection_similarity_relations T c w R).2

/-- Simultaneous transport of the two affine corner operators under a
similarity in the original algebra. -/
theorem radialBlockTransport_affine (T : M) (c : Mˣ) (w : ℂ) (R : ℝ≥0) (z scale pad : ℂ) :
    let B : M := (c:M)*T*(↑(c⁻¹):M)
    let p := radialProjection T.property w R
    let p' := radialProjection B.property w R
    let U := radialBlockTransport T c w R
    let A := scale • (T-algebraMap ℂ M z)
    let A' := scale • (B-algebraMap ℂ M z)
    ((U:M)*((1-p)*A*(1-p) + pad • p)*(↑(U⁻¹):M) =
      (1-p')*A'*(1-p') + pad • p') ∧
    ((U:M)*(p*A*p + pad • (1-p))*(↑(U⁻¹):M) =
      p'*A'*p' + pad • (1-p')) := by
  let B : M := (c:M)*T*(↑(c⁻¹):M)
  let p := radialProjection T.property w R
  let p' := radialProjection B.property w R
  have hp : IsIdempotentElem p := Subtype.ext (isStarProjection_starProjection.isIdempotentElem.eq)
  have hp' : IsIdempotentElem p' := Subtype.ext (isStarProjection_starProjection.isIdempotentElem.eq)
  obtain ⟨hc, hd⟩ := radialProjection_similarity_relations T c w R
  have hfix : p*(T*p) = T*p := radialProjection_intertwining_relation T T T rfl w R
  have hA : p*((scale • (T-algebraMap ℂ M z))*p) = (scale • (T-algebraMap ℂ M z))*p := by
    simp only [sub_mul, mul_sub, hfix, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm, hp.eq]
  have hshift : (c:M)*(scale • (T-algebraMap ℂ M z))*(↑(c⁻¹):M) =
      scale • (B-algebraMap ℂ M z) := by
    simp only [B, mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, Units.mul_inv]
  have h1 := blockTransportUnit_quotient c hp hp' hc hd (scale • (T-algebraMap ℂ M z)) hA pad
  have h2 := blockTransportUnit_restriction c hp hp' hc hd (scale • (T-algebraMap ℂ M z)) hA pad
  dsimp only at h1 h2 ⊢
  rw [hshift] at h1 h2
  exact ⟨h1,h2⟩

/-- Conjugation by a unit preserves the determinant even on singular elements. -/
theorem determinant_unit_conjugation (τ : TracialState M) (c : Mˣ) (T : M) :
    fugledeKadisonDeterminant τ ((c:M)*T*(↑(c⁻¹):M)) = fugledeKadisonDeterminant τ T := by
  let : Nontrivial M := nontrivial_of_tracialState τ
  have h1 : fugledeKadisonDeterminant τ (1 : M) = 1 := by simpa using determinant_pow τ (1 : M) 0
  rw [determinant_mul τ, determinant_mul τ, mul_right_comm, ← determinant_mul τ, Units.mul_inv, h1, one_mul]

end BishopOperators

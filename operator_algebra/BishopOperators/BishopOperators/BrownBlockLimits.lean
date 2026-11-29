import BishopOperators.StrongStarAlgebra
import BishopOperators.HalfPlaneTransport
import OAI.Analysis.IrrationalRotation.Spectral.DeterminantHomogeneity

/-! The determinants of both diagonal blocks survive a bounded strong-*
degeneration of similarities if the full limit has unchanged positive
determinant. The similarity operators themselves need no uniform bound. -/

noncomputable section

open Filter HaagerupSchultz OAI.Invariant233
open scoped Topology ENNReal

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {M : VonNeumannAlgebra H}

omit [Nontrivial H] in
private theorem determinant_finite (τ : TracialState M) (x : M) : fugledeKadisonDeterminant τ x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ ⟨1, zero_lt_one⟩)

/-- Both corners, with identity padding, have the same determinant at the
original and limiting positions. -/
theorem determinant_blocks_of_similarity_limit
    (τ : TracialState M) (Ω : H) (hv : ∀ x : M, τ x = vectorTrace Ω x)
    (T N p P : M) (U : ℕ → Mˣ) (p' : ℕ → M)
    (hp : IsIdempotentElem p) (hP : IsIdempotentElem P) (hp' : ∀ n, IsIdempotentElem (p' n))
    (hinv : p*(T*p) = T*p) (hliminv : P*(N*P) = N*P)
    (hc : ∀ n, p' n * ((U n : M)*p) = (U n : M)*p)
    (hd : ∀ n, p*((↑((U n)⁻¹):M)*p' n) = (↑((U n)⁻¹):M)*p' n)
    (hS : BoundedStrongStarLimit (fun n => (U n : M)*T*(↑((U n)⁻¹):M)) N)
    (hQ : BoundedStrongStarLimit p' P)
    (hfull : fugledeKadisonDeterminant τ T = fugledeKadisonDeterminant τ N)
    (hpos : fugledeKadisonDeterminant τ N ≠ 0) :
    fugledeKadisonDeterminant τ (p*T*p+(1-p)) = fugledeKadisonDeterminant τ (P*N*P+(1-P)) ∧
    fugledeKadisonDeterminant τ ((1-p)*T*(1-p)+p) =
      fugledeKadisonDeterminant τ ((1-P)*N*(1-P)+P) := by
  let : Nontrivial M := nontrivial_of_tracialState τ
  let Δ := fugledeKadisonDeterminant τ
  let X (n : ℕ) : M := (U n : M)*T*(↑((U n)⁻¹):M)
  let q' := fun n => 1 - p' n
  have hcomp : BoundedStrongStarLimit q' (1-P) := (BoundedStrongStarLimit.const 1).sub hQ
  have limbound {a : ℕ → M} {b : M} (L : BoundedStrongStarLimit a b) {v : ℝ≥0∞}
      (hcst : ∀ n, v = Δ (a n)) : v ≤ Δ b := by
    obtain ⟨C,hC⟩ := L.bounded
    exact determinant_le_of_strongStar τ Ω hv a b L.apply L.adjoint hC
      (.of_forall fun n => (hcst n).le)
  have L₁ : BoundedStrongStarLimit (fun n => p' n*X n*p' n+q' n) (P*N*P+(1-P)) :=
    ((hQ.mul hS).mul hQ).add hcomp
  have L₂ : BoundedStrongStarLimit (fun n => q' n*X n*q' n+p' n) ((1-P)*N*(1-P)+P) :=
    ((hcomp.mul hS).mul hcomp).add hQ
  have h₁ : Δ (p*T*p+(1-p)) ≤ Δ (P*N*P+(1-P)) := by
    apply limbound L₁
    intro n
    let W := blockTransportUnit (U n) hp (hp' n) (hc n) (hd n)
    have e := blockTransportUnit_restriction (U n) hp (hp' n) (hc n) (hd n) T hinv (1:ℂ)
    simpa only [one_smul] using
      ((determinant_unit_conjugation τ W (p*T*p+(1:ℂ) • (1-p))).symm.trans (congrArg Δ e))
  have h₂ : Δ ((1-p)*T*(1-p)+p) ≤ Δ ((1-P)*N*(1-P)+P) := by
    apply limbound L₂
    intro n
    let W := blockTransportUnit (U n) hp (hp' n) (hc n) (hd n)
    have e := blockTransportUnit_quotient (U n) hp (hp' n) (hc n) (hd n) T hinv (1:ℂ)
    simpa only [one_smul] using
      ((determinant_unit_conjugation τ W ((1-p)*T*(1-p)+(1:ℂ) • p)).symm.trans (congrArg Δ e))
  have tri (a e : M) (he : IsIdempotentElem e) (ha : e*(a*e) = a*e) :
      Δ a = Δ (e*a*e+(1-e)) * Δ ((1-e)*a*(1-e)+e) := by
    have hz : (1-e)*a*e = 0 := by rw [mul_assoc, sub_mul, one_mul, ha, sub_self]
    simpa only [add_comm e _] using determinant_upperTriangular τ e a he.eq hz
  have hn := tri N P hP hliminv
  have hmul := (tri T p hp hinv).symm.trans (hfull.trans hn)
  apply eq_factors_of_le_of_mul_eq h₁ h₂ hmul _ (determinant_finite τ _) _ (determinant_finite τ _)
  · intro h
    exact hpos (hn.trans (by rw [h, zero_mul]))
  · intro h
    exact hpos (hn.trans (by rw [h, mul_zero]))

/-- Affine normalization and arbitrary nonzero scalar padding in the two
corners. Both conclusions compare determinants in the ambient algebra. -/
theorem determinant_paddedBlocks_of_similarity_limit
    (τ : TracialState M) (Ω : H) (hv : ∀ x : M, τ x = vectorTrace Ω x)
    (T N p P : M) (U : ℕ → Mˣ) (p' : ℕ → M)
    (hp : IsIdempotentElem p) (hP : IsIdempotentElem P) (hp' : ∀ n, IsIdempotentElem (p' n))
    (hinv : p*(T*p) = T*p) (hliminv : P*(N*P) = N*P)
    (hc : ∀ n, p' n * ((U n : M)*p) = (U n : M)*p)
    (hd : ∀ n, p*((↑((U n)⁻¹):M)*p' n) = (↑((U n)⁻¹):M)*p' n)
    (hS : BoundedStrongStarLimit (fun n => (U n : M)*T*(↑((U n)⁻¹):M)) N)
    (hQ : BoundedStrongStarLimit p' P)
    (z d c : ℂ) (hd₀ : d ≠ 0) (hc₀ : c ≠ 0)
    (hfull : fugledeKadisonDeterminant τ (T-algebraMap ℂ M z) =
      fugledeKadisonDeterminant τ (N-algebraMap ℂ M z))
    (hpos : fugledeKadisonDeterminant τ (N-algebraMap ℂ M z) ≠ 0) :
    let A := d • (T-algebraMap ℂ M z)
    let B := d • (N-algebraMap ℂ M z)
    fugledeKadisonDeterminant τ (p*A*p+c • (1-p)) = fugledeKadisonDeterminant τ (P*B*P+c • (1-P)) ∧
    fugledeKadisonDeterminant τ ((1-p)*A*(1-p)+c • p) =
      fugledeKadisonDeterminant τ ((1-P)*B*(1-P)+c • P) := by
  let s := c⁻¹*d
  let F := fun Y : M => s • (Y-algebraMap ℂ M z)
  have hf (a e : M) (he : IsIdempotentElem e) (ha : e*(a*e) = a*e) :
      e*(F a*e) = F a*e := by
    simp only [F, sub_mul, mul_sub, ha, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm, he.eq]
  have hs : BoundedStrongStarLimit (fun n => (U n : M)*F T*(↑((U n)⁻¹):M)) (F N) := by
    have h := (hS.sub (BoundedStrongStarLimit.const (algebraMap ℂ M z))).smul s
    simpa only [F, mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, Units.mul_inv] using h
  have he : fugledeKadisonDeterminant τ (F T) = fugledeKadisonDeterminant τ (F N) := by
    simp only [F, fugledeKadisonDeterminant_smul, hfull]
  have hn : fugledeKadisonDeterminant τ (F N) ≠ 0 := by
    rw [show F N = _ from rfl, fugledeKadisonDeterminant_smul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero hc₀) hd₀))).ne' hpos
  obtain ⟨h₁,h₂⟩ := determinant_blocks_of_similarity_limit τ Ω hv (F T) (F N) p P U p'
    hp hP hp' (hf _ _ hp hinv) (hf _ _ hP hliminv) hc hd hs hQ he hn
  have scal (e a b : M) : c • (e*F a*e+b) = e*(d • (a-algebraMap ℂ M z))*e + c • b := by
    simp only [F, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, s, ←mul_assoc,
      mul_inv_cancel₀ hc₀, one_mul]
  constructor
  · simpa only [←scal, fugledeKadisonDeterminant_smul] using
      congrArg (fun v => ENNReal.ofReal ‖c‖ * v) h₁
  · simpa only [←scal, fugledeKadisonDeterminant_smul] using
      congrArg (fun v => ENNReal.ofReal ‖c‖ * v) h₂

end BishopOperators

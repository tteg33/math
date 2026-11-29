import BishopOperators.HardLogDeterminant
import BishopOperators.HalfPlaneTransport
import BishopOperators.FilterLogBound
import BishopOperators.HalfPlaneRadialSimilarity
import HaagerupSchultz.RadialScaling

/-! Vanishing of a radial subspace when its similar copies approach an
expanding comparison operator and have the limiting determinant. -/
noncomputable section

open MeasureTheory OAI.Invariant233 HaagerupSchultz Filter
open scoped ENNReal NNReal Topology

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}

private theorem radialSubmodule_eq_bot_of_re_trace_nonpos (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (hfaith : ∀ a : M, (a : H →L[ℂ] H) Ω = 0 → a = 0)
    (B : M) (r : ℝ≥0) (h : (τ (radialProjection B.property 0 r)).re ≤ 0) :
    radialSubmodule (B : H →L[ℂ] H) r = ⊥ := by
  let K := radialSubmodule (B : H →L[ℂ] H) r
  let p := radialProjection B.property 0 r
  have hp : (p : H →L[ℂ] H) = K.starProjection := by simp [p, radialProjection, K]
  change (τ p).re ≤ 0 at h
  rw [hτ, vectorTrace, hp] at h
  change RCLike.re (inner ℂ Ω (K.starProjection Ω)) ≤ 0 at h
  rw [inner_re_symm (𝕜 := ℂ) Ω, K.re_inner_starProjection_eq_normSq] at h
  have hn : ‖K.orthogonalProjectionOnto Ω‖ = 0 := by nlinarith [norm_nonneg (K.orthogonalProjectionOnto Ω)]
  have hz := hfaith p (by rw [hp]; exact congrArg Subtype.val (norm_eq_zero.mp hn))
  have hzero : K.starProjection = 0 := by rw [← hp, hz]; rfl
  apply le_antisymm _ bot_le
  intro v hv
  change v = 0
  exact (K.starProjection_eq_self_iff.mpr hv).symm.trans (by rw [hzero]; rfl)

/-- If the trace deficit tends to zero along similarities, a uniform positive
coefficient on the radial mass forces that mass to vanish. -/
theorem radialSubmodule_eq_bot_of_similar_trace_gap (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (hfaith : ∀ a : M, (a : H →L[ℂ] H) Ω = 0 → a = 0)
    (B : M) (C : ℕ → Mˣ) (r : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (v : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0))
    (hle : ∀ j, let P : M := (C j:M)*B*(↑(C j)⁻¹:M)
      ε*(τ (radialProjection P.property 0 r)).re ≤ v j) :
    radialSubmodule (B : H →L[ℂ] H) r = ⊥ := by
  apply radialSubmodule_eq_bot_of_re_trace_nonpos τ Ω hτ hfaith
  have hfix (j : ℕ) : ε*(τ (radialProjection B.property 0 r)).re ≤ v j := by
    have h := hle j
    dsimp only at h
    rwa [radialProjection_trace_similarity τ B (C j) 0 r] at h
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds hv hfix
  exact nonpos_of_mul_nonpos_right h hε

/-- A single family of bounded similarities with vanishing truncation deficit
rules out every radial vector at radii strictly below one. -/
theorem radialSubmodule_eq_bot_of_similar_hardLog_tendsto (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (hfaith : ∀ a : M, (a : H →L[ℂ] H) Ω = 0 → a = 0)
    (B : M) (C : ℕ → Mˣ) (b : ℝ) (hd : fugledeKadisonDeterminant τ B = ENNReal.ofReal (Real.exp b))
    (hlim : Tendsto (fun j => let P : M := (C j:M)*B*(↑(C j)⁻¹:M)
      (τ (cfc (fun x : ℝ => Real.log (max 1 x)) (star P*P))).re) atTop (𝓝 (2*b)))
    (r : ℝ≥0) (hr : (r:ℝ) < 1) : radialSubmodule (B : H →L[ℂ] H) r = ⊥ := by
  let s := ((r:ℝ)+1)/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by dsimp [s]; linarith
  let δ := -Real.log s
  have hδ : 0 < δ := neg_pos.mpr (Real.log_neg hs hs1)
  have hrs : (r:ℝ) < Real.exp (-δ) := by dsimp [δ]; rw [neg_neg, Real.exp_log hs]; dsimp [s]; linarith
  let P j : M := (C j:M)*B*(↑(C j)⁻¹:M)
  let v (j : ℕ) := (τ (cfc (fun x : ℝ => Real.log (max 1 x)) (star (P j)*P j))).re-2*b
  apply radialSubmodule_eq_bot_of_similar_trace_gap τ Ω hτ hfaith B C r (2*δ)
    (mul_pos (by norm_num) hδ) v
  · simpa only [sub_self] using hlim.sub_const (2*b)
  · intro j
    apply radial_zero_trace_le_softplus_gap τ Ω hτ (P j) b _ r δ hδ hrs
    exact (determinant_unit_conjugation τ (C j) B).trans hd

/-- A strong-star similarity limit whose Gram is at least one and whose
determinant agrees with the original forces every inner radial space below
one to vanish. -/
theorem radialSubmodule_eq_bot_of_similar_expanding_limit (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (hfaith : ∀ a : M, (a : H →L[ℂ] H) Ω = 0 → a = 0)
    (B N : M) (C : ℕ → Mˣ) (hd : fugledeKadisonDeterminant τ B = fugledeKadisonDeterminant τ N)
    (hN : 1 ≤ star (N : H →L[ℂ] H) * (N : H →L[ℂ] H)) {K : ℝ}
    (hK : ∀ j, ‖(((C j:M)*B*(↑(C j)⁻¹:M) : M) : H →L[ℂ] H)‖ ≤ K)
    (hs : ∀ v, Tendsto (fun j => (((C j:M)*B*(↑(C j)⁻¹:M) : M) : H →L[ℂ] H) v)
      atTop (𝓝 ((N : H →L[ℂ] H) v)))
    (hs' : ∀ v, Tendsto (fun j => star (((C j:M)*B*(↑(C j)⁻¹:M) : M) : H →L[ℂ] H) v)
      atTop (𝓝 (star (N : H →L[ℂ] H) v)))
    (r : ℝ≥0) (hr : (r:ℝ)<1) : radialSubmodule (B : H →L[ℂ] H) r = ⊥ := by
  let P (j : ℕ) : M := (C j:M)*B*(↑(C j)⁻¹:M)
  let u := (vectorTrace Ω (cfc (fun x : ℝ => Real.log (max 1 x))
      (star (N : H →L[ℂ] H)*(N : H →L[ℂ] H)))).re
  apply radialSubmodule_eq_bot_of_similar_hardLog_tendsto τ Ω hτ hfaith B C (u/2)
    (hd.trans (determinant_expanding_gram τ Ω hτ N hN)) _ r hr
  have h := truncatedGramLog_trace_tendsto τ Ω hτ P (N : H →L[ℂ] H) hK hs hs'
  simpa only [show 2*(u/2)=u by ring] using h

end BishopOperators

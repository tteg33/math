import BishopOperators.SoftplusPowers
import HaagerupSchultz.DiskDimensionTrace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A soft cutoff for small singular values, valid also when the operator
itself has no bounded inverse. The secant of the regularized trace logarithm
bounds the tracial size of this cutoff. -/

noncomputable section

open Real OAI.Invariant233 HaagerupSchultz Filter Set
open scoped HaagerupSchultz Topology ENNReal NNReal

namespace BishopOperators

private theorem scalar_filter_secant {x k : ℝ} (hx : 0 ≤ x) :
    k * (1 + exp k * x)⁻¹ ≤ log (x + 1) - log (x + exp (-k)) := by
  let w := (1 + exp k * x)⁻¹
  have hw : 0 < w := inv_pos.mpr (by positivity)
  have hw1 : w ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith [mul_nonneg (exp_pos k).le hx])
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show exp k ∈ Ioi 0 from exp_pos k) (sub_nonneg.mpr hw1) hw.le (sub_add_cancel 1 w)
  simp only [log_one, smul_eq_mul, mul_zero, zero_add, log_exp, mul_one] at hj
  have h₁ : x+1 ≠ 0 := by positivity
  have h₂ : x+exp (-k) ≠ 0 := by positivity
  rw [← log_div h₁ h₂]
  rw [mul_comm]
  change w*k ≤ _
  convert hj using 2
  dsimp [w]
  rw [exp_neg]
  field_simp [show 1+exp k*x ≠ 0 by positivity, exp_ne_zero, h₂]
  ring

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An operator form of the scalar secant inequality on the positive spectrum. -/
theorem filter_log_secant {G : A} (hG : 0 ≤ G) (k : ℝ) :
    k • cfc (fun x : ℝ => (1 + exp k*x)⁻¹) G ≤
      CFC.log (G + 1) - CFC.log (G + exp (-k) • (1 : A)) := by
  have hsa := hG.isSelfAdjoint
  have hpos (x : ℝ) (hx : x ∈ spectrum ℝ G) : 0 ≤ x := spectrum_nonneg_of_nonneg hG hx
  have hfi : ContinuousOn (fun x : ℝ => (1+exp k*x)⁻¹) (spectrum ℝ G) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    have := hpos x hx
    positivity
  have hlog (e : ℝ) (he : 0 < e) :
      cfc (fun x : ℝ => Real.log (x+e)) G = CFC.log (G + e • (1:A)) := by
    have hh : ContinuousOn Real.log ((fun x : ℝ => x+e) '' spectrum ℝ G) := by
      apply Real.continuousOn_log.mono
      rintro _ ⟨x,hx,rfl⟩
      exact ne_of_gt (add_pos_of_nonneg_of_pos (hpos x hx) he)
    rw [cfc_comp' Real.log (fun x : ℝ => x+e) G hh (by fun_prop) hsa,
      cfc_add_const e (fun x : ℝ => x) G (by fun_prop) hsa, cfc_id' ℝ G hsa, Algebra.algebraMap_eq_smul_one]
    rfl
  have hcont (e : ℝ) (he : 0 < e) :
      ContinuousOn (fun x : ℝ => Real.log (x+e)) (spectrum ℝ G) :=
    ContinuousOn.log (by fun_prop) (fun x hx => ne_of_gt (add_pos_of_nonneg_of_pos (hpos x hx) he))
  rw [← cfc_const_mul k _ G hfi, ← (show cfc (fun x : ℝ => log (x+1)) G = CFC.log (G + 1) by simpa using hlog 1 one_pos), ← hlog _ (exp_pos _),
    ← cfc_sub _ _ G (hcont 1 one_pos) (hcont _ (exp_pos _))]
  exact cfc_mono (fun x hx => scalar_filter_secant (hpos x hx))
    (continuousOn_const.mul hfi) ((hcont _ one_pos).sub (hcont _ (exp_pos _)))

omit [PartialOrder A] [StarOrderedRing A] in
private theorem regularized_log_lower (τ : TracialState A) (B : A) (b : ℝ)
    (hd : fugledeKadisonDeterminant τ B = ENNReal.ofReal (exp b)) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    2*(n:ℝ)*b ≤ (τ (CFC.log (star (B^n)*B^n+ε • (1:A)))).re := by
  let : Nontrivial A := nontrivial_of_tracialState τ
  have h := iInf_le (fun e : {t : ℝ // 0<t} => ENNReal.ofReal
    (exp ((τ (CFC.log (star (B^n)*B^n+e.val • (1:A)))).re / 2))) ⟨ε,hε⟩
  change fugledeKadisonDeterminant τ (B^n) ≤ _ at h
  rw [determinant_pow, hd, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul] at h
  have hh := exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp h)
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

private theorem powerFilter_exp_eq (B : M) (δ : ℝ) (n : ℕ) :
    powerFilterIn B.property (⟨exp (-δ), (exp_pos _).le⟩ : ℝ≥0) n =
      cfc (fun x : ℝ => (1+exp (2*δ*n)*x)⁻¹) (star (B^n)*B^n) := by
  let : PartialOrder M := CStarAlgebra.spectralOrder M
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let G := star (B^n)*B^n
  let k := 2*δ*n
  let inc : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
  have hg := star_mul_self_nonneg (B^n)
  have hga : 0 ≤ inc G := star_mul_self_nonneg ((B : H →L[ℂ] H)^n)
  have hne (x : ℝ) (hx : x ∈ spectrum ℝ G) : 1+exp k*x ≠ 0 := by
    have := spectrum_nonneg_of_nonneg hg hx
    positivity
  have hne' (x : ℝ) (hx : x ∈ spectrum ℝ (inc G)) : 1+exp k*x ≠ 0 := by
    have := spectrum_nonneg_of_nonneg hga hx
    positivity
  apply Subtype.ext
  change Ring.inverse _ = inc (cfc (fun x : ℝ => (1+exp k*x)⁻¹) G)
  rw [inc.map_cfc (fun x : ℝ => (1+exp k*x)⁻¹) G (ContinuousOn.inv₀ (by fun_prop) hne)
      (by fun_prop) hg.isSelfAdjoint hga.isSelfAdjoint,
    cfc_inv _ _ hne' (by fun_prop) hga.isSelfAdjoint,
    cfc_const_add 1 (fun x : ℝ => exp k*x) (inc G) (by fun_prop) hga.isSelfAdjoint,
    cfc_const_mul_id (exp k) _ hga.isSelfAdjoint, map_one]
  congr 2
  change star (((exp (-δ)^n)⁻¹) • ((B : H →L[ℂ] H)^n)) * _ = _
  rw [star_smul, star_trivial, smul_mul_smul_comm]
  have hc : ((exp (-δ)^n)⁻¹)*((exp (-δ)^n)⁻¹) = exp k := by
    rw [← exp_nat_mul, ← exp_neg, ← exp_add]
    congr 1
    dsimp [k]
    ring
  change (((exp (-δ)^n)⁻¹)*((exp (-δ)^n)⁻¹)) • (star ((B: H →L[ℂ] H)^n)*((B: H →L[ℂ] H)^n)) = _
  rw [hc]
  rfl

/-- A radial subspace strictly below unit rate is bounded by the one-step
positive logarithmic moment minus the full determinant logarithm. The
operator may be singular and the determinant is only required to be positive. -/
theorem radial_zero_trace_le_softplus_gap (τ : TracialState M) (Ω : H)
    (hτ : ∀ x : M, τ x = vectorTrace Ω x) (B : M) (b : ℝ)
    (hd : fugledeKadisonDeterminant τ B = ENNReal.ofReal (exp b))
    (r : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (hr : (r:ℝ)<exp (-δ)) :
    (2*δ)*(τ (radialProjection B.property 0 r)).re ≤
      (τ (cfc (fun x:ℝ => Real.log (max 1 x)) (star B*B))).re - 2*b := by
  let : PartialOrder M := CStarAlgebra.spectralOrder M
  let : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let s : ℝ≥0 := ⟨exp (-δ), (exp_pos _).le⟩
  let m := (τ (cfc (fun x : ℝ => log (max 1 x)) (star B*B))).re
  obtain ⟨f,hf,hbound⟩ := radialProjection_filter_trace_lower τ Ω hτ B.property 0 (s:=s) hr
  have hlim : Tendsto (fun n : ℕ => (m-2*b) + log 2 / n) atTop (𝓝 (m-2*b)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (log 2))
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hf) hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk : 0 ≤ 2*δ*n := by positivity
  have hsec := τ.re_mono (filter_log_secant (star_mul_self_nonneg (B^n)) (2*δ*n))
  rw [map_sub, Complex.sub_re] at hsec
  have hlin (c : ℝ) (x : M) : (τ (c • x)).re = c*(τ x).re := by
    rw [τ.toContinuousLinearMap.map_smul_of_tower]
    simp [Complex.real_smul]
  rw [hlin, ← powerFilter_exp_eq] at hsec
  have hlow := regularized_log_lower τ B b hd n _ (exp_pos (-(2*δ*n)))
  have hu := trace_softplus_gram_pow_le τ B n
  have hx := hbound n
  simp only [map_zero, sub_zero] at hx
  have hmul := mul_le_mul_of_nonneg_left hx hk
  change 2*δ*f n ≤ m-2*b+log 2/n
  have haux : 2*δ*f n - (m-2*b) ≤ log 2 / n := by
    apply (le_div_iff₀ hn').mpr
    dsimp only [s,m] at *
    linarith only [hmul,hsec,hlow,hu]
  linarith only [haux]

end BishopOperators

import BishopOperators.BrownTriangular
import BishopOperators.Upstream.RegularizedLog
import HaagerupSchultz.DiskDimensionCutoff
import HaagerupSchultz.SpectralTrace

/-!
# Upper semicontinuity of the determinant under bounded strong-* convergence

At every positive regularization the logarithm is continuous on a common
compact interval bounded away from zero. Strong functional calculus gives
convergence of the vector trace. The infimum over regularizations gives a
one-sided bound for the possibly singular determinant.
-/

noncomputable section

open Filter Set MeasureTheory OAI.Invariant233 HaagerupSchultz
open scoped Topology ENNReal CStarAlgebra HaagerupSchultz

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

private theorem regularized_gram_spectrum {B : H →L[ℂ] H} {D : ℝ} (hD : ‖B‖ ≤ D) (ε : ℝ) :
    spectrum ℝ (star B*B + ε • 1) ⊆ Icc ε (D^2 + ε) := by
  intro x hx
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.add_singleton_eq] at hx
  obtain ⟨y,hy,j,hj,rfl⟩ := Set.mem_add.mp hx
  obtain rfl : j = ε := Set.mem_singleton_iff.mp hj
  have hy0 : 0 ≤ y := spectrum_star_mul_self_nonneg _ hy
  have hyn := spectrum.norm_le_norm_of_mem hy
  rw [Real.norm_of_nonneg hy0, CStarRing.norm_star_mul_self, ←sq] at hyn
  exact ⟨by linarith, add_le_add (hyn.trans (pow_le_pow_left₀ (norm_nonneg _) hD 2)) le_rfl⟩

/-- Strong convergence of the regularized positive Gram logarithm for
a uniformly bounded strongly-* convergent sequence of operators. -/
theorem strong_regularizedLog_of_strongStar {A : ℕ → H →L[ℂ] H} {B : H →L[ℂ] H}
    (hA : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (B v)))
    (hstar : ∀ v, Tendsto (fun n => star (A n) v) atTop (𝓝 (star B v)))
    {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C) {ε : ℝ} (hε : 0 < ε) (v : H) :
    Tendsto (fun n => CFC.log (star (A n) * A n + ε • 1) v) atTop
      (𝓝 (CFC.log (star B * B + ε • 1) v)) := by
  let G (X : H →L[ℂ] H) := star X * X + ε • 1
  let D := max C ‖B‖
  let K := Icc ε (D^2 + ε)
  have hs (X : H →L[ℂ] H) : IsSelfAdjoint (G X) :=
    (IsSelfAdjoint.star_mul_self X).add ((IsSelfAdjoint.all ε).smul (IsSelfAdjoint.one _))
  have hconv (w : H) : Tendsto (fun n => G (A n) w) atTop (𝓝 (G B w)) := by
    have hbound (n : ℕ) : ‖star (A n)‖ ≤ C := by simpa using hC n
    exact (apply_strongly_convergent hstar hbound (hA w)).add tendsto_const_nhds
  have hlog : ContinuousOn Real.log K := Real.continuousOn_log.mono (fun x hx => (hε.trans_le hx.1).ne')
  let F : C(K, ℝ) := ⟨fun t => Real.log t, continuousOn_iff_continuous_domRestrict.mp hlog⟩
  have heq {X : H →L[ℂ] H} (hsp : spectrum ℝ (G X) ⊆ K) :
      cfcHomSuperset (hs X) hsp F = CFC.log (G X) := by
    rw [cfcHomSuperset_apply]
    change _ = cfc Real.log (G X)
    rw [cfc_apply Real.log (G X) (hs X) (hlog.mono hsp)]
    rfl
  have h := cfc_strong_tendsto_on (fun n => hs (A n)) (hs B) hconv isCompact_Icc
    (fun n => regularized_gram_spectrum ((hC n).trans (le_max_left _ _)) ε)
    (regularized_gram_spectrum (le_max_right C ‖B‖) ε) F v
  simpa only [heq] using h

/-- The determinant is upper semicontinuous for bounded strong-* convergence
when the trace is represented by the same vector throughout. -/
theorem limsup_determinant_le_of_strongStar {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hv : ∀ x : M, τ x = vectorTrace Ω x)
    (A : ℕ → M) (B : M)
    (hA : ∀ v, Tendsto (fun n => (A n : H →L[ℂ] H) v) atTop (𝓝 ((B : H →L[ℂ] H) v)))
    (hstar : ∀ v, Tendsto (fun n => star (A n : H →L[ℂ] H) v) atTop (𝓝 (star (B : H →L[ℂ] H) v)))
    {C : ℝ} (hC : ∀ n, ‖(A n : H →L[ℂ] H)‖ ≤ C) :
    limsup (fun n => fugledeKadisonDeterminant τ (A n)) atTop ≤ fugledeKadisonDeterminant τ B := by
  let f (X : M) (ε : {r : ℝ // 0 < r}) :=
    ENNReal.ofReal (Real.exp ((τ (CFC.log (star X*X + ε.val • 1))).re / 2))
  change _ ≤ ⨅ ε, f B ε
  apply le_iInf
  intro ε
  have he (X : M) : τ (CFC.log (star X*X + ε.val • 1)) =
      vectorTrace Ω (CFC.log (star (X : H →L[ℂ] H) * X + ε.val • 1)) := by
    rw [hv]
    change vectorTrace Ω (M.toStarSubalgebra.subtype _) = _
    rw [Upstream.regularizedLog_map M.toStarSubalgebra.subtype X ε.val ε.property]
    rfl
  have h := strong_regularizedLog_of_strongStar hA hstar hC ε.property Ω
  have hi : Tendsto (fun n => τ (CFC.log (star (A n) * A n + ε.val • 1))) atTop
      (𝓝 (τ (CFC.log (star B*B + ε.val • 1)))) := by
    simp only [he]
    exact tendsto_const_nhds.inner h
  have hf : Tendsto (fun n => f (A n) ε) atTop (𝓝 (f B ε)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_re.continuousAt.tendsto.comp hi).div_const 2))
  rw [← hf.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n => iInf_le (f (A n)) ε)

/-- In particular, a determinant lower bound shared by every approximant
persists at a bounded strong-* limit. -/
theorem determinant_le_of_strongStar {M : VonNeumannAlgebra H} (τ : TracialState M) (Ω : H)
    (hv : ∀ x : M, τ x = vectorTrace Ω x) (A : ℕ → M) (B : M)
    (hA : ∀ v, Tendsto (fun n => (A n : H →L[ℂ] H) v) atTop (𝓝 ((B : H →L[ℂ] H) v)))
    (hstar : ∀ v, Tendsto (fun n => star (A n : H →L[ℂ] H) v) atTop (𝓝 (star (B : H →L[ℂ] H) v)))
    {C : ℝ} (hC : ∀ n, ‖(A n : H →L[ℂ] H)‖ ≤ C)
    {d : ℝ≥0∞} (hd : ∀ᶠ n : ℕ in atTop, d ≤ fugledeKadisonDeterminant τ (A n)) :
    d ≤ fugledeKadisonDeterminant τ B := by
  apply le_trans _ (limsup_determinant_le_of_strongStar τ Ω hv A B hA hstar hC)
  simpa using (limsup_le_limsup hd)

/-- Two finite positive corner determinants bounded above by their normal
limits both attain equality whenever their products agree. -/
theorem eq_factors_of_le_of_mul_eq {a b c d : ℝ≥0∞}
    (ha : a ≤ c) (hb : b ≤ d) (h : a*b = c*d) (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (hd : d ≠ 0) (hd' : d ≠ ⊤) : a=c ∧ b=d := by
  have hR : a.toReal * b.toReal = c.toReal * d.toReal := by
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  have haR := ENNReal.toReal_mono hc' ha
  have hbR := ENNReal.toReal_mono hd' hb
  have hcR := ENNReal.toReal_pos hc hc'
  have hdR := ENNReal.toReal_pos hd hd'
  have ha' : a.toReal = c.toReal := by
    apply le_antisymm haR
    by_contra! hlt
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hbR ENNReal.toReal_nonneg hdR).ne hR
  have hb' : b.toReal = d.toReal := by
    rw [ha'] at hR
    exact mul_left_cancel₀ hcR.ne' hR
  exact ⟨(ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hc' ha) hc').mp ha',
    (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hd' hb) hd').mp hb'⟩

end BishopOperators

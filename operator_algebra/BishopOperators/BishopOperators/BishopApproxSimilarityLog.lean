import HaagerupSchultz.DiskDimensionCutoff

/-! Strong continuity of the logarithmic Gram operator for exterior translates
of a strongly-star convergent sequence of contractions. -/

noncomputable section

open Filter Set
open scoped Topology

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

private def shiftedOp (z : ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H := z • 1 - A

private theorem norm_shiftedOp_le (z : ℂ) {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    ‖shiftedOp z A‖ ≤ ‖z‖ + 1 := by
  exact (norm_sub_le _ _).trans (add_le_add (by simp [norm_smul]) hA)

private theorem shiftedGram_spectrum (z : ℂ) (hz : 1 < ‖z‖) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    spectrum ℝ (star (shiftedOp z A) * shiftedOp z A) ⊆ Icc ((‖z‖-1)^2) ((‖z‖+1)^2) := by
  let B := shiftedOp z A
  have hlow (x : H) : (‖z‖-1) * ‖x‖ ≤ ‖B x‖ := by
    have hA' := A.le_of_opNorm_le hA x
    have h := norm_sub_norm_le (z • x) (A x)
    rw [norm_smul] at h
    change _ ≤ ‖z • x - A x‖
    linarith only [h, hA', sub_mul ‖z‖ 1 ‖x‖, one_mul ‖x‖]
  have horder : algebraMap ℝ (H →L[ℂ] H) ((‖z‖-1)^2) ≤ star B * B := by
    apply ContinuousLinearMap.le_def.mpr
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨(IsSelfAdjoint.star_mul_self B).sub (IsSelfAdjoint.algebraMap _ (.all _)), fun x => ?_⟩
    let d := (‖z‖-1)^2
    change 0 ≤ (inner ℂ (B.adjoint (B x) - d • x) x).re
    rw [inner_sub_left, Complex.sub_re, ContinuousLinearMap.adjoint_inner_left,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hs (u : H) : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    rw [hs, hs]
    have hh := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hz.le) (norm_nonneg _)) (hlow x) 2
    simpa [d, mul_pow] using sub_nonneg.mpr hh
  intro t ht
  refine ⟨(algebraMap_le_iff_le_spectrum (IsSelfAdjoint.star_mul_self B)).mp horder _ ht, ?_⟩
  have hb := norm_shiftedOp_le z hA
  apply (le_abs_self t).trans
  calc
    |t| ≤ ‖star B * B‖ := spectrum.norm_le_norm_of_mem ht
    _ = ‖B‖^2 := by rw [CStarRing.norm_star_mul_self, sq]
    _ ≤ (‖z‖+1)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- The logarithms of the translated Gram operators converge strongly. The strict
exterior condition bounds their spectra away from zero uniformly in the index. -/
theorem logGram_translate_tendsto_of_contractions {P : ℕ → H →L[ℂ] H} {N : H →L[ℂ] H}
    (hp : ∀ k, ‖P k‖ ≤ 1) (hn : ‖N‖ ≤ 1)
    (hstrong : ∀ v, Tendsto (fun k => P k v) atTop (𝓝 (N v)))
    (hstar : ∀ v, Tendsto (fun k => star (P k) v) atTop (𝓝 (star N v)))
    (z : ℂ) (hz : 1 < ‖z‖) (v : H) :
    Tendsto (fun k => CFC.log (star (z • 1 - P k) * (z • 1 - P k)) v) atTop
      (𝓝 (CFC.log (star (z • 1 - N) * (z • 1 - N)) v)) := by
  let A k := shiftedOp z (P k)
  let B := shiftedOp z N
  let K := Icc ((‖z‖ - 1)^2) ((‖z‖ + 1)^2)
  have hs (x : H) : Tendsto (fun k => A k x) atTop (𝓝 (B x)) :=
    tendsto_const_nhds.sub (hstrong x)
  have hs' (x : H) : Tendsto (fun k => star (A k) x) atTop (𝓝 (star B x)) := by
    simpa only [A, B, shiftedOp, star_sub, sub_apply] using
      (tendsto_const_nhds (x := (star (z • (1 : H →L[ℂ] H))) x)).sub (hstar x)
  have hgram (x : H) : Tendsto (fun k => (star (A k) * A k) x) atTop
      (𝓝 ((star B * B) x)) :=
    HaagerupSchultz.apply_strongly_convergent hs' (fun k => (norm_star _).le.trans (norm_shiftedOp_le z (hp k))) (hs x)
  have hc : ContinuousOn Real.log K := Real.continuousOn_log.mono fun t ht =>
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hz)) ht.1)
  let f : C(K, ℝ) := ⟨_, hc.domRestrict⟩
  have he {X : H →L[ℂ] H} (hx : IsSelfAdjoint X) (hsp : spectrum ℝ X ⊆ K) :
      cfcHomSuperset hx hsp f = CFC.log X := by
    rw [cfcHomSuperset_apply, CFC.log, cfc_apply Real.log X hx (hc.mono hsp)]
    rfl
  have h := HaagerupSchultz.cfc_strong_tendsto_on (fun k => IsSelfAdjoint.star_mul_self (A k))
    (IsSelfAdjoint.star_mul_self B) hgram isCompact_Icc (fun k => shiftedGram_spectrum z hz (P k) (hp k))
    (shiftedGram_spectrum z hz N hn) f v
  simpa only [he, A, B, shiftedOp] using h

end BishopOperators

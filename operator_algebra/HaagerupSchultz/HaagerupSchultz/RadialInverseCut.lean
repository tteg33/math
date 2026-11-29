import HaagerupSchultz.RadialSpectralLimit
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! The adjoint inverse reverses the sign of every normalized Gram logarithm.
The open and closed radial cuts at reciprocal radii are orthogonal complements. -/

open Filter Set NormedSpace
open scoped Topology InnerProductSpace

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

omit [Nontrivial H] in
/-- The Gram of the adjoint inverse is the inverse of the original Gram,
including after taking powers. Hence normalized logarithms reverse sign exactly. -/
theorem normalizedLogPower_adjointInverse (u : (H →L[ℂ] H)ˣ) (n : ℕ) :
    normalizedLogPower (↑(star u)⁻¹ : H →L[ℂ] H) n = -normalizedLogPower (u : H →L[ℂ] H) n := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  let G := star (u^n) * u^n
  have he : (star (((star u)⁻¹)^n) * ((star u)⁻¹)^n) = G⁻¹ := by
    simp only [G, mul_inv_rev, star_pow, star_inv, star_star, inv_pow]
  have hg : star ((↑(star u)⁻¹ : H →L[ℂ] H)^n) * (↑(star u)⁻¹ : H →L[ℂ] H)^n = ↑G⁻¹ :=
    congrArg (fun v : (H →L[ℂ] H)ˣ => (v : H →L[ℂ] H)) he
  have hp : IsStrictlyPositive (G : H →L[ℂ] H) := ⟨star_mul_self_nonneg ((u : H →L[ℂ] H)^n), G.isUnit⟩
  have hlog : CFC.log (↑G⁻¹ : H →L[ℂ] H) = -CFC.log (G : H →L[ℂ] H) := by
    have h := Ring.inverse_exp (CFC.log (G : H →L[ℂ] H))
    rw [CFC.exp_log _ hp, Ring.inverse_unit] at h
    rw [h, CFC.log_exp _ (IsSelfAdjoint.log.neg)]
  unfold normalizedLogPower
  rw [hg, hlog, smul_neg]
  rfl

omit [Nontrivial H] in
private theorem openLower_orthogonal_iff (L : H →L[ℂ] H) (a : ℝ) (x : H) :
    x ∈ (openLowerSpectralSpace L a)ᗮ ↔ ∀ f : LowSpectralCutoff a, cfc f.fn L x = 0 := by
  let K := ⨆ f : LowSpectralCutoff a, (cfc f.fn L).range
  have horth : K.topologicalClosureᗮ = Kᗮ := by
    apply le_antisymm (Submodule.orthogonal_le (Submodule.le_topologicalClosure _))
    rw [← K.orthogonal_orthogonal_eq_closure]
    exact Submodule.le_orthogonal_orthogonal _
  change x ∈ K.topologicalClosureᗮ ↔ _
  rw [horth, show Kᗮ = ⨅ f : LowSpectralCutoff a, (cfc f.fn L).rangeᗮ from
    (Submodule.iInf_orthogonal _).symm, Submodule.mem_iInf]
  apply forall_congr'
  intro f
  have ha : IsSelfAdjoint (cfc f.fn L) := cfc_predicate f.fn L
  rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, ha.star_eq]
  rfl

omit [Nontrivial H] in
private theorem cfc_reflection {L : H →L[ℂ] H} (hL : IsSelfAdjoint L) (f : ℝ → ℝ)
    (hf : Continuous f) : cfc f (-L) = cfc (fun t => f (-t)) L := by
  rw [cfc_comp' f (fun t : ℝ => -t) L hf.continuousOn continuous_neg.continuousOn hL,
    cfc_neg_id L hL]

/-- A closed logarithmic radial cut equals the orthogonal complement of the
open reflected spectral cut. The strict support in the open cut fixes the endpoint. -/
theorem radialAtLog_eq_orthogonal_reflected {S L : H →L[ℂ] H}
    (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (a : ℝ) :
    radialAtLog S a = (openLowerSpectralSpace (-L) (-a))ᗮ := by
  ext x
  rw [mem_radialAtLog_iff_high_cutoff hS hL hconv hC, openLower_orthogonal_iff]
  constructor
  · intro hx f
    obtain ⟨d, hda, hdf⟩ := f.support
    rw [cfc_reflection hL f.fn f.continuous]
    exact hx (-d) (by linarith) _ (f.continuous.comp continuous_neg) (fun t => f.bounded (-t))
      (fun t ht => hdf (-t) (by linarith))
  · intro hx b hab g hg hgb hgz
    let f : LowSpectralCutoff (-a) := ⟨(fun t => g (-t)), hg.comp continuous_neg,
      fun t => hgb (-t), -b, by linarith, fun t ht => hgz (-t) (by linarith)⟩
    have h := hx f
    rw [cfc_reflection hL f.fn f.continuous] at h
    simpa only [f, neg_neg] using h

/-- The closed radial subspace at `exp a` for `S` is orthogonal to the entire
open radial subspace at reciprocal radius for the adjoint inverse of `S`.
Their orthogonal direct sum exhausts the Hilbert space. -/
theorem radialAtLog_eq_openAdjointInverse_orthogonal (u : (H →L[ℂ] H)ˣ)
    {L : H →L[ℂ] H} (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower (u : H →L[ℂ] H) n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower (u : H →L[ℂ] H) n‖ ≤ C) (a : ℝ) :
    radialAtLog (u : H →L[ℂ] H) a = (openRadialAtLog (↑(star u)⁻¹ : H →L[ℂ] H) (-a))ᗮ := by
  let v := (star u)⁻¹
  have hb (x : H) : Tendsto (fun n => normalizedLogPower (v : H →L[ℂ] H) n x) atTop (𝓝 ((-L) x)) := by
    simpa only [v, normalizedLogPower_adjointInverse, neg_apply] using (hconv x).neg
  have hcv (n : ℕ) : ‖normalizedLogPower (v : H →L[ℂ] H) n‖ ≤ C := by
    simpa only [v, normalizedLogPower_adjointInverse, norm_neg] using hC n
  rw [radialAtLog_eq_orthogonal_reflected u.isUnit hL hconv hC,
    openLowerSpectralSpace_eq_openRadial v.isUnit hL.neg hb hcv]

/-- At a radius with no jump for the adjoint inverse, the two closed radial
cuts are complementary as well. -/
theorem radialAtLog_eq_adjointInverse_orthogonal_of_continuity (u : (H →L[ℂ] H)ˣ)
    {L : H →L[ℂ] H} (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower (u : H →L[ℂ] H) n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower (u : H →L[ℂ] H) n‖ ≤ C) (a : ℝ)
    (hcont : openRadialAtLog (↑(star u)⁻¹ : H →L[ℂ] H) (-a) =
      radialAtLog (↑(star u)⁻¹ : H →L[ℂ] H) (-a)) :
    radialAtLog (u : H →L[ℂ] H) a = (radialAtLog (↑(star u)⁻¹ : H →L[ℂ] H) (-a))ᗮ := by
  rw [radialAtLog_eq_openAdjointInverse_orthogonal u hL hconv hC, hcont]

end HaagerupSchultz

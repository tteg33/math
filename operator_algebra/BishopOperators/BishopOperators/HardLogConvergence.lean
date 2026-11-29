import BishopOperators.SoftplusPowers
import HaagerupSchultz.DiskDimensionCutoff

/-! Strong-star convergence on bounded sets controls the one-step truncation
in the power bound, even when some factors have a kernel. -/

noncomputable section
open Set Filter OAI.Invariant233 HaagerupSchultz
open scoped Topology

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous functions of the Gram operators converge strongly for a
uniformly bounded, strongly-star convergent family. -/
theorem cfc_gram_tendsto_of_strongStar {P : ℕ → H →L[ℂ] H} {N : H →L[ℂ] H}
    {C : ℝ} (hC : ∀ k, ‖P k‖ ≤ C)
    (hs : ∀ v, Tendsto (fun k => P k v) atTop (𝓝 (N v)))
    (hs' : ∀ v, Tendsto (fun k => star (P k) v) atTop (𝓝 (star N v)))
    {f : ℝ → ℝ} (hf : Continuous f) (v : H) :
    Tendsto (fun k => cfc f (star (P k)*P k) v) atTop (𝓝 (cfc f (star N*N) v)) := by
  rcases subsingleton_or_nontrivial H with h | h
  · simpa only [Subsingleton.elim v 0, map_zero] using (tendsto_const_nhds (x := (0:H)))
  let R := max C ‖N‖
  let K := Icc (-(R^2)) (R^2)
  have hsp (A : H →L[ℂ] H) (hA : ‖A‖ ≤ R) : spectrum ℝ (star A*A) ⊆ K := by
    intro x hx
    apply abs_le.mp ((spectrum.norm_le_norm_of_mem hx).trans _)
    rw [CStarRing.norm_star_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg A) hA 2
  let F : C(K, ℝ) := ⟨fun x => f x, hf.comp continuous_subtype_val⟩
  have hhom {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hb : spectrum ℝ A ⊆ K) :
      cfcHomSuperset ha hb F = cfc f A := by
    rw [cfcHomSuperset_apply, cfc_apply f A ha hf.continuousOn]
    rfl
  have hgram (x : H) : Tendsto (fun k => (star (P k)*P k) x) atTop (𝓝 ((star N*N) x)) :=
    apply_strongly_convergent hs' (fun k => (norm_star _).le.trans (hC k)) (hs x)
  have h := cfc_strong_tendsto_on (fun k => IsSelfAdjoint.star_mul_self (P k))
    (IsSelfAdjoint.star_mul_self N) hgram isCompact_Icc
    (fun k => hsp _ ((hC k).trans (le_max_left _ _))) (hsp _ (le_max_right _ _)) F v
  simpa only [hhom] using h

theorem truncatedGramLog_trace_tendsto {M : VonNeumannAlgebra H}
    (τ : TracialState M) (Ω : H) (hτ : ∀ a : M, τ a = vectorTrace Ω a)
    (P : ℕ → M) (N : H →L[ℂ] H) {C : ℝ} (hC : ∀ k, ‖(P k : H →L[ℂ] H)‖ ≤ C)
    (hs : ∀ v, Tendsto (fun k => (P k : H →L[ℂ] H) v) atTop (𝓝 (N v)))
    (hs' : ∀ v, Tendsto (fun k => star (P k : H →L[ℂ] H) v) atTop (𝓝 (star N v))) :
    Tendsto (fun k => (τ (cfc (fun x : ℝ => Real.log (max 1 x)) (star (P k)*P k))).re) atTop
      (𝓝 (vectorTrace Ω (cfc (fun x : ℝ => Real.log (max 1 x)) (star N*N))).re) := by
  let f (x : ℝ) := Real.log (max 1 x)
  have hf : Continuous f := (continuous_const.max continuous_id).log
      fun x => ne_of_gt (zero_lt_one.trans_le (le_max_left 1 x))
  have hmap (a : M) : ((cfc f (star a*a) : M) : H →L[ℂ] H) =
      cfc f (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) := by
    let φ : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
    change φ (cfc f (star a*a)) = cfc f (star (φ a)*φ a)
    rw [φ.map_cfc f _ hf.continuousOn (by fun_prop) (IsSelfAdjoint.star_mul_self a)
      (by rw [map_mul, map_star]; exact IsSelfAdjoint.star_mul_self _), map_mul, map_star]
  simp_rw [hτ]
  change Tendsto (fun k => (inner ℂ Ω (((cfc f (star (P k)*P k) : M) : H →L[ℂ] H) Ω)).re) atTop _
  simp_rw [hmap]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_const_nhds.inner (cfc_gram_tendsto_of_strongStar hC hs hs' hf Ω))

/-- When the limiting Gram operator dominates one, truncation leaves its
logarithm unchanged. -/
theorem truncatedGramLog_eq_log {N : H →L[ℂ] H} (hle : 1 ≤ star N*N) :
    cfc (fun x : ℝ => Real.log (max 1 x)) (star N*N) = CFC.log (star N*N) := by
  apply cfc_congr
  intro x hx
  change Real.log (max 1 x) = Real.log x
  rw [max_eq_right ((one_le_cfc_iff (fun x : ℝ => x) (star N*N)).mp (by
    rw [cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self N)]; exact hle) x hx)]

end BishopOperators

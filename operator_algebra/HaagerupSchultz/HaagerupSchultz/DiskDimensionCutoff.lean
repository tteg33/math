import HaagerupSchultz.Radial
import HaagerupSchultz.NormalizedLogPower
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! A non-scalar strong limit of normalized logarithms of powers forces a
nonzero proper radial subspace. The logarithms and calculus are taken on
the original Hilbert space. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem apply_strongly_convergent {A : ℕ → H →L[ℂ] H} {B : H →L[ℂ] H}
    (hA : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (B v)))
    {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C) {v : ℕ → H} {w : H}
    (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => A n (v n)) atTop (𝓝 (B w)) := by
  have he : Tendsto (fun n => A n (v n - w)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (A n).le_of_opNorm_le (hC n) _) ?_
    simpa using (hv.sub_const w).norm.const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using he.add (hA w)

private theorem cfc_on_subset_bound {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    {s : Set ℝ} [CompactSpace s] (hs : spectrum ℝ a ⊆ s) (f : C(s, ℝ)) :
    ‖cfcHomSuperset ha hs f‖ ≤ ‖f‖ := by
  rw [cfcHomSuperset_apply, norm_cfcHom a _ ha]
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  exact f.norm_coe_le_norm ⟨x, hs x.2⟩

/-- Uniformly bounded selfadjoint sequences admit strong continuous functional
calculus on any common compact spectral set. -/
theorem cfc_strong_tendsto_on {A : ℕ → H →L[ℂ] H} {B : H →L[ℂ] H}
    (hA : ∀ n, IsSelfAdjoint (A n)) (hB : IsSelfAdjoint B)
    (hAB : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (B v)))
    {s : Set ℝ} (hs : IsCompact s)
    (hAs : ∀ n, spectrum ℝ (A n) ⊆ s) (hBs : spectrum ℝ B ⊆ s) (f : C(s, ℝ)) :
    ∀ v, Tendsto (fun n => cfcHomSuperset (hA n) (hAs n) f v) atTop
      (𝓝 (cfcHomSuperset hB hBs f v)) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    have h : ContinuousMap.const s r = algebraMap ℝ C(s, ℝ) r := rfl
    intro v
    simp only [h, AlgHomClass.commutes]
    exact tendsto_const_nhds
  | id => simpa only [cfcHomSuperset_id] using hAB
  | star_id =>
    simpa only [map_star, cfcHomSuperset_id, (hA _).star_eq, hB.star_eq] using hAB
  | add f g hf hg =>
    intro v
    simpa only [map_add, add_apply] using (hf v).add (hg v)
  | mul f g hf hg =>
    intro v
    simp only [map_mul, mul_apply_eq_comp]
    exact apply_strongly_convergent hf (fun n => cfc_on_subset_bound (hA n) (hAs n) f) (hg v)
  | frequently f hf =>
    intro v
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (3 * (‖v‖ + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨g, hgf, hconv⟩ := frequently_iff.mp hf (Metric.ball_mem_nhds f hδ)
    have hfg : ‖f - g‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hgf
    have hd {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (has : spectrum ℝ a ⊆ s) :
        dist (cfcHomSuperset ha has f v) (cfcHomSuperset ha has g v) ≤ δ * ‖v‖ := by
      rw [dist_eq_norm, ← sub_apply, ← map_sub]
      exact (cfcHomSuperset ha has (f - g)).le_of_opNorm_le
        ((cfc_on_subset_bound ha has _).trans hfg.le) _
    have hsmall : δ * ‖v‖ < ε / 3 := by
      dsimp [δ]
      have hd' : 0 < ‖v‖ + 1 := by positivity
      field_simp
      linarith
    filter_upwards [Metric.tendsto_nhds.mp (hconv v) (ε / 3) (by positivity)] with n hn
    calc
      _ ≤ _ := dist_triangle _ (cfcHomSuperset (hA n) (hAs n) g v) _
      _ ≤ _ := add_le_add (hd (hA n) (hAs n)) (dist_triangle _ (cfcHomSuperset hB hBs g v) _)
      _ < ε := by rw [dist_comm (cfcHomSuperset hB hBs g v)]; linarith [hd hB hBs]

end HaagerupSchultz

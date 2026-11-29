import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A norm-limit criterion for normalized displacements in a real Hilbert space.
For the logarithms of the power moduli of an invertible operator the relevant
estimate is an upper bound on each increment in tracial L² norm. The theorem
below isolates the Hilbert-space consequence of that estimate. -/

open Filter
open scoped Topology InnerProductSpace

namespace HaagerupSchultz

private theorem exists_drift_record (f : ℕ → ℝ) {a b : ℝ} (hab : b < a)
    (hlow : ∀ n : ℕ, 0 < n → a * n ≤ f n) (k : ℕ) :
    ∃ N : ℕ, k < N ∧ ∀ j ≤ N, f j - b * j ≤ f N - b * N := by
  classical
  let h (i : ℕ) := f i - b * i
  obtain ⟨p, _, hp⟩ := (Finset.range (k + 1)).exists_max_image h (by simp)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (h p / (a-b)) 0)
  have hn0 : 0 < n := by exact_mod_cast (le_max_right _ _).trans_lt hn
  have hs : h p < h n := by
    have hx := (div_lt_iff₀ (sub_pos.mpr hab)).mp ((le_max_left _ _).trans_lt hn)
    dsimp [h] at hx ⊢
    nlinarith [hlow n hn0]
  obtain ⟨N, hN, hmax⟩ := (Finset.range (n + 1)).exists_max_image h (by simp)
  have hlarge : k < N := by
    by_contra! hNk
    exact ((hmax n (by simp)).trans (hp N (Finset.mem_range.mpr (by omega)))).not_gt hs
  exact ⟨N, hlarge, fun j hj => hmax j (Finset.mem_range.mpr (by
    have := Finset.mem_range.mp hN; omega))⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_at_record (x : ℕ → E) {b : ℝ} (hb : 0 < b)
    {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (hlow : b * k ≤ ‖x k‖)
    (hrec : ‖x (N-k)‖ - b * (N-k : ℕ) ≤ ‖x N‖ - b * N)
    (hinc : ‖x N - x k‖ ≤ ‖x (N-k)‖)
    (hN : 0 < ‖x N‖) :
    b ≤ ⟪(‖x N‖)⁻¹ • x N, (k : ℝ)⁻¹ • x k⟫_ℝ := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [Nat.cast_sub hkN] at hrec
  have hd : ‖x N - x k‖ ≤ ‖x N‖ - b * k := by linarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hl := pow_le_pow_left₀ (mul_nonneg hb.le hkR.le) hlow 2
  rw [norm_sub_sq_real] at hs
  have hh : b * ‖x N‖ * k ≤ ⟪x N, x k⟫_ℝ := by nlinarith
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp [hN.ne', hkR.ne']
  nlinarith

/-- If displacements obey the shift bound
`‖x (n+k) - x n‖ ≤ ‖x k‖`, their normalized values converge in norm.
The proof uses Fekete's lemma and compares two late vectors with a common
direction at a record index. -/
theorem normalized_displacement_tendsto [CompleteSpace E] (x : ℕ → E)
    (hinc : ∀ n k, ‖x (n+k) - x n‖ ≤ ‖x k‖) :
    ∃ v : E, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x n) atTop (𝓝 v) := by
  have hsub : Subadditive (fun n => ‖x n‖) := by
    intro n k
    calc
      ‖x (n+k)‖ ≤ ‖x (n+k) - x n‖ + ‖x n‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith [hinc n k]
  have hbdd : BddBelow (Set.range (fun n : ℕ => ‖x n‖ / n)) :=
    ⟨0, by rintro _ ⟨n,rfl⟩; positivity⟩
  let a := hsub.lim
  let y (n : ℕ) := (n : ℝ)⁻¹ • x n
  have hnorm (n : ℕ) : ‖y n‖ = ‖x n‖ / n := by
    simp [y, norm_smul, div_eq_inv_mul]
  have hlim : Tendsto (fun n => ‖y n‖) atTop (𝓝 a) := by
    simpa only [hnorm] using hsub.tendsto_lim hbdd
  have ha : 0 ≤ a := ge_of_tendsto' hlim (fun n => norm_nonneg _)
  have hlow (n : ℕ) (hn : 0 < n) : a * n ≤ ‖x n‖ :=
    (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp (hsub.lim_le_div hbdd hn.ne')
  rcases ha.eq_or_lt with hzero | hpos
  · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    simpa only [← hzero] using hlim
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  -- Choose a nearby smaller speed so that the square of the error fits in ε²/4.
  have hopen : ∀ᶠ b : ℝ in 𝓝 a, a^2 - b^2 < (ε/2)^2 := by
    apply (isOpen_lt (continuous_const.sub (continuous_id.pow 2)) continuous_const).mem_nhds
    change a^2 - a^2 < (ε/2)^2
    rw [sub_self]
    positivity
  obtain ⟨b, hb0, hba, hbclose⟩ : ∃ b : ℝ, 0 < b ∧ b < a ∧ a^2 - b^2 < (ε/2)^2 := by
    have he := ((hopen.and (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[<] a, b < a)
    obtain ⟨b, ⟨hgood,hb⟩, hlt⟩ := he.exists
    exact ⟨b,hb,hlt,hgood⟩
  have hevent : ∀ᶠ n in atTop, ‖y n‖^2 - b^2 < (ε/2)^2 :=
    ((hlim.pow 2).sub_const _).eventually (gt_mem_nhds hbclose)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hevent.and (eventually_gt_atTop 0))
  refine ⟨n₀, ?_⟩
  intro k hk m hm
  obtain ⟨N, hNmax, hrec⟩ := exists_drift_record (fun n => ‖x n‖) hba hlow (max k m)
  have hN0 : 0 < N := by omega
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hN : 0 < ‖x N‖ := (mul_pos hpos hNR).trans_le (hlow N hN0)
  let d := (‖x N‖)⁻¹ • x N
  have hd : ‖d‖ = 1 := by simp [d, norm_smul, hN.ne']
  have hclose (j : ℕ) (hj : n₀ ≤ j) (hjN : j ≤ N) : dist (y j) (b • d) < ε / 2 := by
    obtain ⟨hbound,hjpos⟩ := hn₀ j hj
    have hf : ‖x N - x j‖ ≤ ‖x (N-j)‖ := by
      simpa only [Nat.add_sub_of_le hjN] using hinc j (N-j)
    have hinner : b ≤ ⟪d, y j⟫_ℝ := inner_at_record x hb0 hjpos hjN
      ((mul_le_mul_of_nonneg_right hba.le (Nat.cast_nonneg j)).trans (hlow _ hjpos))
      (hrec _ (Nat.sub_le _ _)) hf hN
    have hn : ‖b • d‖ = b := by simp [norm_smul, hd, abs_of_pos hb0]
    rw [dist_eq_norm]
    have hs := norm_sub_sq_real (y j) (b • d)
    rw [real_inner_smul_right, real_inner_comm d (y j), hn] at hs
    nlinarith [mul_le_mul_of_nonneg_left hinner hb0.le, norm_nonneg (y j - b • d)]
  have hk' := hclose k hk (by omega)
  have hm' := hclose m hm (by omega)
  calc
    dist (y k) (y m) ≤ dist (y k) (b • d) + dist (y m) (b • d) := dist_triangle_right _ _ _
    _ < ε := by linarith

/-- The displacement at every positive time lies beyond the supporting
hyperplane through the limiting velocity. -/
theorem normalized_displacement_support (x : ℕ → E)
    (hinc : ∀ n k, ‖x (n+k) - x n‖ ≤ ‖x k‖) {v : E}
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x n) atTop (𝓝 v))
    {k : ℕ} (hk : 0 < k) :
    ‖(k : ℝ)⁻¹ • x k - v‖ ^ 2 ≤ ‖(k : ℝ)⁻¹ • x k‖ ^ 2 - ‖v‖ ^ 2 := by
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have ha : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  let y := fun n : ℕ => (n : ℝ)⁻¹ • x n
  have hy : Tendsto y atTop (𝓝 v) := hv
  have hsub : Subadditive (fun n => ‖x n‖) := by
    intro n j
    have h := norm_le_norm_sub_add (x (n+j)) (x n)
    linarith [hinc n j]
  have hbdd : BddBelow (Set.range (fun n : ℕ => ‖x n‖ / n)) :=
    ⟨0, by rintro _ ⟨n,rfl⟩; positivity⟩
  have heq : hsub.lim = ‖v‖ := tendsto_nhds_unique (hsub.tendsto_lim hbdd) (by
    simpa [y, norm_smul, div_eq_inv_mul] using hy.norm)
  have hlow (n : ℕ) (hn : 0 < n) : ‖v‖ * n ≤ ‖x n‖ := by
    rw [← heq]
    exact (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp (hsub.lim_le_div hbdd hn.ne')
  have hdir : Tendsto (fun n => (‖y n‖)⁻¹ • y n) atTop (𝓝 (‖v‖⁻¹ • v)) :=
    (hy.norm.inv₀ ha.ne').smul hy
  have hb (b : ℝ) (hb : 0 < b) (hba : b < ‖v‖) : b ≤ ⟪‖v‖⁻¹ • v, y k⟫_ℝ := by
    choose N hN hrec using (fun j : ℕ => exists_drift_record (fun i => ‖x i‖) hba hlow (max k j))
    have ht : Tendsto N atTop atTop := tendsto_atTop.mpr fun j =>
      (eventually_ge_atTop j).mono fun n hn => hn.trans ((le_max_right _ _).trans (hN n).le)
    apply ge_of_tendsto' ((hdir.comp ht).inner (𝕜 := ℝ) (tendsto_const_nhds (x := y k)))
    intro j
    have hn : k ≤ N j := (le_max_left _ _).trans (hN j).le
    have hnpos := hk.trans_le hn
    have hnR : (0 : ℝ) < N j := by exact_mod_cast hnpos
    have hnorm : ‖y (N j)‖⁻¹ • y (N j) = ‖x (N j)‖⁻¹ • x (N j) := by
      simp only [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnR.le), mul_inv_rev,
        inv_inv, smul_smul, mul_assoc, mul_inv_cancel₀ hnR.ne', mul_one]
    change b ≤ ⟪‖y (N j)‖⁻¹ • y (N j), y k⟫_ℝ
    rw [hnorm]
    have hdist : ‖x (N j) - x k‖ ≤ ‖x (N j-k)‖ := by simpa [Nat.add_sub_of_le hn] using hinc k (N j-k)
    exact inner_at_record x hb hk hn
      ((mul_le_mul_of_nonneg_right hba.le (Nat.cast_nonneg _)).trans (hlow k hk))
      (hrec j (N j - k) (Nat.sub_le _ _)) hdist
      ((mul_pos ha hnR).trans_le (hlow _ hnpos))
  have hlim : ‖v‖ ≤ ⟪‖v‖⁻¹ • v, y k⟫_ℝ := by
    by_contra! h
    obtain ⟨b,hl,hu⟩ := exists_between (max_lt ha h)
    exact (hb b ((le_max_left _ _).trans_lt hl) hu).not_gt ((le_max_right _ _).trans_lt hl)
  rw [real_inner_smul_left, ← div_eq_inv_mul] at hlim
  have hpair := (le_div_iff₀ ha).mp hlim
  rw [real_inner_comm] at hpair
  change ‖y k - v‖ ^ 2 ≤ ‖y k‖ ^ 2 - ‖v‖ ^ 2
  rw [norm_sub_sq_real]; nlinarith

end HaagerupSchultz

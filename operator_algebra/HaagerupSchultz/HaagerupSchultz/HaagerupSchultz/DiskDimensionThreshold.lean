import HaagerupSchultz.DiskDimensionCutoff

/-! Nonconstant asymptotic logarithmic growth separates vectors at two
spectral thresholds and produces a nontrivial radial subspace. -/

noncomputable section

open Filter Set Asymptotics
open scoped Topology NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

private theorem normalizedLog_cfc_tendsto {S L : H →L[ℂ] H} (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (f : ℝ → ℝ) (hf : Continuous f) (x : H) :
    Tendsto (fun n => cfc f (normalizedLogPower S n) x) atTop (𝓝 (cfc f L x)) := by
  let R := max C ‖L‖
  let K := Icc (-R) R
  have hspec (A : H →L[ℂ] H) (hA : ‖A‖ ≤ R) : spectrum ℝ A ⊆ K := by
    intro t ht
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem ht).trans hA)
  let F : C(K, ℝ) := ⟨fun t => f t, hf.comp continuous_subtype_val⟩
  have heq {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hb : spectrum ℝ A ⊆ K) :
      cfcHomSuperset ha hb F = cfc f A := by
    rw [cfcHomSuperset_apply, cfc_apply f A ha hf.continuousOn]
    rfl
  have h := cfc_strong_tendsto_on (normalizedLogPower_selfAdjoint S) hL hconv isCompact_Icc
    (fun n => hspec _ ((hC n).trans (le_max_left _ _))) (hspec _ (le_max_right _ _)) F x
  simpa only [heq] using h

omit [Nontrivial H] in
private theorem low_cutoff_bound (S : H →L[ℂ] H) (hS : IsUnit S) {n : ℕ} (hn : n ≠ 0)
    (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1)
    (hsupp : ∀ t, a < t → f t = 0) (x : H) :
    ‖(S ^ n) (cfc f (normalizedLogPower S n) x)‖ ≤ Real.exp a ^ n * ‖x‖ := by
  let L := normalizedLogPower S n
  let E := fun t : ℝ => Real.exp ((n : ℝ) * t)
  rw [norm_pow_apply_eq_exp_normalizedLogPower S hS hn]
  change ‖(cfc E L * cfc f L) x‖ ≤ _
  rw [← cfc_mul E f L (by dsimp [E]; fun_prop) hf.continuousOn]
  apply ContinuousLinearMap.le_of_opNorm_le
  apply norm_cfc_le (pow_nonneg (Real.exp_pos _).le _)
  intro t _
  by_cases ht : t ≤ a
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_nat_mul]
    exact (mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le n) (hb t)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht) n)
  · simp [hsupp _ (lt_of_not_ge ht), (Real.exp_pos a).le]

omit [Nontrivial H] in
private theorem high_cutoff_bound (S : H →L[ℂ] H) (hS : IsUnit S) {n : ℕ} (hn : n ≠ 0)
    (b : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ 1)
    (hsupp : ∀ t, t < b → g t = 0) (x : H) :
    ‖cfc g (normalizedLogPower S n) x‖ ≤ Real.exp (-b) ^ n * ‖(S ^ n) x‖ := by
  let L := normalizedLogPower S n
  let E := fun t : ℝ => Real.exp ((n : ℝ) * t)
  let D := fun t : ℝ => Real.exp ((n : ℝ) * -t) * g t
  have hprod : cfc D L * cfc E L = cfc g L := by
    rw [← cfc_mul D E L (by dsimp [D]; fun_prop) (by dsimp [E]; fun_prop)]
    apply cfc_congr
    intro t _
    dsimp [D, E]
    rw [mul_neg, Real.exp_neg]
    field_simp
  have hbound : ‖cfc D L‖ ≤ Real.exp (-b) ^ n := by
    apply norm_cfc_le (pow_nonneg (Real.exp_pos _).le _)
    intro t _
    by_cases ht : b ≤ t
    · change ‖Real.exp ((n : ℝ) * -t) * g t‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_nat_mul]
      exact (mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le n) (hb t)).trans
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg ht)) n)
    · simp [D, hsupp _ (lt_of_not_ge ht), (Real.exp_pos (-b)).le]
  rw [norm_pow_apply_eq_exp_normalizedLogPower S hS hn]
  change ‖cfc g L x‖ ≤ _ * ‖cfc E L x‖
  rw [← hprod]
  exact (cfc D L).le_of_opNorm_le hbound _

/-- A continuous low cutoff of the strong logarithmic limit gives radial vectors. -/
theorem low_cutoff_mem {S L : H →L[ℂ] H} (hS : IsUnit S)
    (hL : IsSelfAdjoint L) (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C)
    (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1)
    (hsupp : ∀ t, a < t → f t = 0) (x : H) :
    cfc f L x ∈ radialVectors S ⟨Real.exp a, (Real.exp_pos a).le⟩ := by
  refine ⟨fun n => cfc f (normalizedLogPower S n) x,
    normalizedLog_cfc_tendsto hL hconv hC f hf x, fun s hs => ?_⟩
  apply isBigO_iff.mpr
  refine ⟨‖x‖, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.exp a < s at hs
  rw [Real.norm_of_nonneg (pow_nonneg ((Real.exp_pos a).le.trans hs.le) n), mul_comm ‖x‖]
  exact (low_cutoff_bound S hS hn.ne' a hf hb hsupp x).trans (by
    gcongr)

/-- Every high cutoff separated from a radial rate annihilates that radial space. -/
theorem high_cutoff_annihilates {S L : H →L[ℂ] H} (hS : IsUnit S)
    (hL : IsSelfAdjoint L) (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C)
    {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ 1)
    (hsupp : ∀ t, t < b → g t = 0)
    {x : H} (hx : x ∈ radialVectors S ⟨Real.exp a, (Real.exp_pos a).le⟩) :
    cfc g L x = 0 := by
  obtain ⟨u, hu, hrate⟩ := hx
  obtain ⟨s, hs₁, hs₂⟩ := exists_between (Real.exp_lt_exp.mpr hab)
  have hs : 0 ≤ s := (Real.exp_pos a).le.trans hs₁.le
  obtain ⟨K, hK⟩ := isBigO_iff.mp (hrate s hs₁)
  have hlim : Tendsto (fun n => cfc g (normalizedLogPower S n) (u n)) atTop (𝓝 (cfc g L x)) :=
    apply_strongly_convergent (normalizedLog_cfc_tendsto hL hconv hC g hg) (C := (1 : ℝ))
      (fun _ => norm_cfc_le zero_le_one (fun t _ => hb t)) hu
  apply tendsto_nhds_unique hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs3 : Real.exp (-b) * s < 1 := by
    rw [Real.exp_neg, inv_mul_lt_one₀ (Real.exp_pos _)]
    exact hs₂
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (g := fun n : ℕ => K * (Real.exp (-b) * s) ^ n) ?_
  · filter_upwards [eventually_gt_atTop 0, hK] with n hn hKn
    rw [Real.norm_of_nonneg (pow_nonneg hs n)] at hKn
    calc
      _ ≤ _ := high_cutoff_bound S hS hn.ne' b hg hb hsupp (u n)
      _ ≤ _ := mul_le_mul_of_nonneg_left hKn (pow_nonneg (Real.exp_pos _).le n)
      _ = _ := by rw [mul_pow]; ring
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (Real.exp_pos _).le hs) hs3).const_mul K

omit [Nontrivial H] in
/-- If the normalized logarithmic singular growth has a non-scalar strong
limit, a positive threshold separates a nonzero proper radial subspace. -/
theorem exists_nontrivial_radialSubmodule_of_normalizedLogPower
    (S : H →L[ℂ] H) (hS : IsUnit S) (L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (hnonscalar : ∀ c : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) c)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) :
    ∃ r : ℝ≥0, 0 < r ∧ radialSubmodule S r ≠ ⊥ ∧ radialSubmodule S r ≠ ⊤ := by
  let : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with h | h
    · let := h
      exact (hnonscalar 0 (Subsingleton.elim _ _)).elim
    · exact h
  have hspec : (spectrum ℝ L).Nontrivial := by
    by_contra h
    obtain ⟨c, hc⟩ := ContinuousFunctionalCalculus.spectrum_nonempty L hL (R := ℝ)
    apply hnonscalar c
    exact CFC.eq_algebraMap_of_spectrum_subset_singleton L c
      (fun t ht => (Set.not_nontrivial_iff.mp h) ht hc) hL
  obtain ⟨u, hu, v, hv, huv⟩ := hspec.exists_lt
  obtain ⟨a, hua, hav⟩ := exists_between huv
  obtain ⟨b, hab, hbv⟩ := exists_between hav
  let f := fun t : ℝ => min 1 (max 0 (a - t))
  let g := fun t : ℝ => min 1 (max 0 (t - b))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hf₁ (t : ℝ) : ‖f t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ f t from le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  have hg₁ (t : ℝ) : ‖g t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ g t from le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  have hf₀ (t : ℝ) (ht : a < t) : f t = 0 := by simp [f, sub_nonpos.mpr ht.le]
  have hg₀ (t : ℝ) (ht : t < b) : g t = 0 := by simp [g, sub_nonpos.mpr ht.le]
  have nonzero (F : ℝ → ℝ) (hF : Continuous F) (z : ℝ) (hz : z ∈ spectrum ℝ L)
      (hpos : 0 < F z) : cfc F L ≠ 0 := by
    intro h
    have hnorm := norm_apply_le_norm_cfc F L hz hF.continuousOn hL
    rw [h, norm_zero, Real.norm_of_nonneg hpos.le] at hnorm
    exact hpos.not_ge hnorm
  have hfne : cfc f L ≠ 0 := nonzero f hf u hu (lt_min one_pos (lt_max_of_lt_right (sub_pos.mpr hua)))
  have hgne : cfc g L ≠ 0 := nonzero g hg v hv (lt_min one_pos (lt_max_of_lt_right (sub_pos.mpr hbv)))
  let r : ℝ≥0 := ⟨Real.exp a, (Real.exp_pos _).le⟩
  refine ⟨r, Real.exp_pos _, ?_, ?_⟩
  · intro hbot
    apply hfne
    apply ContinuousLinearMap.ext
    intro x
    have hx : cfc f L x ∈ radialSubmodule S r :=
      low_cutoff_mem hS hL hconv hC a hf hf₁ hf₀ x
    rw [hbot] at hx
    exact hx
  · intro htop
    apply hgne
    apply ContinuousLinearMap.ext
    intro x
    apply high_cutoff_annihilates hS hL hconv hC hab hg hg₁ hg₀
    change x ∈ radialSubmodule S r
    rw [htop]
    exact Submodule.mem_top

end HaagerupSchultz

import HaagerupSchultz.DiskDimensionThreshold

/-! The closed radial subspace of an invertible operator is the right limit
of its open logarithmic spectral cuts. At a spectral atom the right limit
retains the endpoint eigenspace. -/

open Filter Set
open scoped Topology NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- A continuous cutoff which vanishes strictly before the indicated upper endpoint. -/
structure LowSpectralCutoff (a : ℝ) where
  fn : ℝ → ℝ
  continuous : Continuous fn
  bounded : ∀ t, ‖fn t‖ ≤ 1
  support : ∃ b < a, ∀ t, b < t → fn t = 0

/-- Closed span of the ranges of continuous cutoffs supported strictly below `a`. -/
noncomputable def openLowerSpectralSpace (L : H →L[ℂ] H) (a : ℝ) : Submodule ℂ H :=
  (⨆ f : LowSpectralCutoff a, (cfc f.fn L).range).topologicalClosure

/-- The radial space with radius parameterized by its logarithm. -/
noncomputable def radialAtLog (S : H →L[ℂ] H) (a : ℝ) : Submodule ℂ H :=
  radialSubmodule S ⟨Real.exp a, (Real.exp_pos a).le⟩

noncomputable instance (S : H →L[ℂ] H) (a : ℝ) : (radialAtLog S a).HasOrthogonalProjection := by
  let r : ℝ≥0 := ⟨Real.exp a, (Real.exp_pos a).le⟩
  change (radialSubmodule S r).HasOrthogonalProjection
  infer_instance

/-- A radial cut approached strictly from below, retaining no jump at the endpoint. -/
noncomputable def openRadialAtLog (S : H →L[ℂ] H) (a : ℝ) : Submodule ℂ H :=
  (⨆ b : {b : ℝ // b < a}, radialAtLog S b).topologicalClosure

variable {S L : H →L[ℂ] H}

omit [CompleteSpace H] [Nontrivial H] in
/-- Increasing the logarithmic threshold enlarges its radial subspace. -/
theorem radialAtLog_mono (S : H →L[ℂ] H) : Monotone (radialAtLog S) := by
  intro a b hab x hx
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u, hu, fun t ht => h t ((Real.exp_le_exp.mpr hab).trans_lt ht)⟩

omit [CompleteSpace H] [Nontrivial H] in
private theorem mem_radialAtLog_of_larger {a : ℝ} {x : H}
    (hall : ∀ c : ℝ, a < c → x ∈ radialAtLog S c) : x ∈ radialAtLog S a := by
  let r : ℝ≥0 := ⟨Real.exp a, (Real.exp_pos a).le⟩
  change x ∈ radialVectors S r
  rw [radialVectors_eq_iInter S r]
  apply Set.mem_iInter.mpr
  intro s
  apply Set.mem_iInter.mpr
  intro hrs
  have hs : Real.exp a < (s : ℝ) := hrs
  have hpos := (Real.exp_pos a).trans hs
  have h := hall (Real.log s) ((Real.lt_log_iff_exp_lt hpos).mpr hs)
  let t : ℝ≥0 := ⟨Real.exp (Real.log s), (Real.exp_pos _).le⟩
  have he : t = s := NNReal.eq (Real.exp_log hpos)
  change x ∈ radialVectors S t at h
  simpa only [he] using h

/-- A continuous cutoff with value one below `b` and zero above `d` for `b < d`. -/
noncomputable def logCutoffRamp (b d t : ℝ) := min 1 (max 0 ((d-t)/(d-b)))

theorem continuous_ramp (b d : ℝ) : Continuous (logCutoffRamp b d) := by unfold logCutoffRamp; fun_prop

theorem ramp_mem (b d t : ℝ) : 0 ≤ logCutoffRamp b d t ∧ logCutoffRamp b d t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem ramp_zero {b d : ℝ} (hbd : b < d) {t : ℝ} (h : d < t) : logCutoffRamp b d t = 0 := by
  simp [logCutoffRamp, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hbd.le)]

theorem ramp_one {b d : ℝ} (hbd : b < d) {t : ℝ} (h : t < b) : logCutoffRamp b d t = 1 := by
  unfold logCutoffRamp
  apply min_eq_left
  exact (one_le_div₀ (sub_pos.mpr hbd)).mpr (by linarith) |>.trans (le_max_right _ _)

/-- A cutoff strictly above a closed threshold kills its radial space.
Conversely, this condition on all continuous high cutoffs characterizes the space. -/
theorem mem_radialAtLog_iff_high_cutoff (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (a : ℝ) (x : H) :
    x ∈ radialAtLog S a ↔ ∀ (b : ℝ), a < b → ∀ (g : ℝ → ℝ), Continuous g →
      (∀ t, ‖g t‖ ≤ 1) → (∀ t, t < b → g t = 0) → cfc g L x = 0 := by
  refine ⟨fun hx b hab g hg hb hz => high_cutoff_annihilates hS hL hconv hC hab hg hb hz hx, ?_⟩
  intro ht
  apply mem_radialAtLog_of_larger
  intro c hac
  obtain ⟨b, hab, hbc⟩ := exists_between hac
  let f := logCutoffRamp b c
  let g := fun t => 1 - f t
  have hf := continuous_ramp b c
  have hg : Continuous g := continuous_const.sub hf
  have hgb (t : ℝ) : ‖g t‖ ≤ 1 := by
    change ‖1 - logCutoffRamp b c t‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (ramp_mem b c t).2)]
    linarith [(ramp_mem b c t).1]
  have hgx := ht b hab g hg hgb (fun t h => by simp [g, f, ramp_one hbc h])
  have hop : cfc g L = 1 - cfc f L := by
    rw [show g = fun t => (fun _ : ℝ => (1 : ℝ)) t - f t from rfl,
      cfc_sub _ _ _ continuousOn_const hf.continuousOn, cfc_const_one ℝ L (ha := hL)]
  rw [hop] at hgx
  change x - cfc f L x = 0 at hgx
  rw [sub_eq_zero.mp hgx]
  exact low_cutoff_mem hS hL hconv hC c hf
    (fun t => by rw [Real.norm_of_nonneg (ramp_mem b c t).1]; exact (ramp_mem b c t).2)
    (fun _ h => ramp_zero hbc h) x

/-- Every upper ramp with a plateau extending strictly past the radial threshold
acts as the identity on the closed radial space. -/
theorem logCutoffRamp_fix (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) {a b d : ℝ} (hab : a < b) (hbd : b < d)
    {x : H} (hx : x ∈ radialAtLog S a) : cfc (logCutoffRamp b d) L x = x := by
  let f := logCutoffRamp b d
  let g := fun t => 1 - f t
  have hf := continuous_ramp b d
  have hg : Continuous g := continuous_const.sub hf
  have hgb (t : ℝ) : ‖g t‖ ≤ 1 := by
    change ‖1 - logCutoffRamp b d t‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (ramp_mem b d t).2)]
    linarith [(ramp_mem b d t).1]
  have ht := (mem_radialAtLog_iff_high_cutoff hS hL hconv hC a x).mp hx b hab g hg hgb
    (fun t h => by simp [g, f, ramp_one hbd h])
  have hop : cfc g L = 1 - cfc f L := by
    rw [show g = fun t => (fun _ : ℝ => (1 : ℝ)) t - f t from rfl,
      cfc_sub _ _ _ continuousOn_const hf.continuousOn, cfc_const_one ℝ L (ha := hL)]
  rw [hop] at ht
  exact (sub_eq_zero.mp ht).symm

/-- A radial vector is exactly fixed by a lower cutoff at every larger threshold. -/
theorem exists_lowCutoff_fix (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) {a c : ℝ} (hac : a < c)
    {x : H} (hx : x ∈ radialAtLog S a) : ∃ f : LowSpectralCutoff c, cfc f.fn L x = x := by
  obtain ⟨b,hab,hbc⟩ := exists_between hac
  obtain ⟨d,hbd,hdc⟩ := exists_between hbc
  refine ⟨⟨logCutoffRamp b d, continuous_ramp b d, ?_, d, hdc, fun _ h => ramp_zero hbd h⟩,
    logCutoffRamp_fix hS hL hconv hC hab hbd hx⟩
  intro t
  rw [Real.norm_of_nonneg (ramp_mem b d t).1]
  exact (ramp_mem b d t).2

/-- An open spectral cut equals the closed span of the radial spaces at smaller radii. -/
theorem openLowerSpectralSpace_eq_openRadial (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (a : ℝ) :
    openLowerSpectralSpace L a = openRadialAtLog S a := by
  unfold openLowerSpectralSpace openRadialAtLog
  apply le_antisymm <;> apply Submodule.topologicalClosure_mono <;> apply iSup_le
  · intro f x hx
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨b,hba,hb⟩ := f.support
    apply (le_iSup (fun c : {b : ℝ // b < a} => radialAtLog S c) ⟨b,hba⟩)
    exact low_cutoff_mem hS hL hconv hC b f.continuous f.bounded hb y
  · intro b x hx
    obtain ⟨f,hfx⟩ := exists_lowCutoff_fix hS hL hconv hC b.property hx
    exact (le_iSup (fun f : LowSpectralCutoff a => (cfc f.fn L).range) f) ⟨x,hfx⟩

/-- Right-continuous spectral description of the closed radial subspace,
valid even when `a` is an eigenvalue of the limiting logarithm. -/
theorem radialAtLog_eq_iInf_openLowerSpectral (hS : IsUnit S) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower S n x) atTop (𝓝 (L x)))
    {C : ℝ} (hC : ∀ n, ‖normalizedLogPower S n‖ ≤ C) (a : ℝ) :
    radialAtLog S a = ⨅ c : {t : ℝ // a < t}, openLowerSpectralSpace L c := by
  apply le_antisymm
  · apply le_iInf
    intro c x hx
    obtain ⟨f,hfx⟩ := exists_lowCutoff_fix hS hL hconv hC c.property hx
    exact Submodule.le_topologicalClosure _ <|
      (le_iSup (fun f : LowSpectralCutoff (c : ℝ) => (cfc f.fn L).range) f) ⟨x,hfx⟩
  · intro x hx
    apply mem_radialAtLog_of_larger
    intro c hac
    have hm := ((Submodule.mem_iInf _).mp hx) (⟨c,hac⟩ : {t : ℝ // a < t})
    rw [openLowerSpectralSpace_eq_openRadial hS hL hconv hC] at hm
    have hle : openRadialAtLog S c ≤ radialAtLog S c := by
      exact (⨆ b : {t : ℝ // t < c}, radialAtLog S b).topologicalClosure_minimal
        (iSup_le fun b => radialAtLog_mono S b.property.le) (radialVectors_isClosed S _)
    exact hle hm

end HaagerupSchultz

import HaagerupSchultz.VacuumSpectralCut
import HaagerupSchultz.VacuumStrongLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Strong convergence of radial projections at continuity points of the limiting
vacuum spectral measure, from convergence of the logarithmic limits. -/

open Filter Set MeasureTheory OAI.Invariant233
open scoped Topology InnerProductSpace HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

private theorem cfc_tendsto_uniform (A : ℕ → H →L[ℂ] H) {L : H →L[ℂ] H}
    (ha : ∀ n, IsSelfAdjoint (A n)) (hL : IsSelfAdjoint L)
    (ht : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (L x)))
    {C : ℝ} (hc : ∀ n, ‖A n‖ ≤ C) (f : ℝ → ℝ) (hf : Continuous f) (x : H) :
    Tendsto (fun n => cfc f (A n) x) atTop (𝓝 (cfc f L x)) := by
  let R := max C ‖L‖
  let K := Icc (-R) R
  have hspec (T : H →L[ℂ] H) (hT : ‖T‖ ≤ R) : spectrum ℝ T ⊆ K := by
    intro t ht; exact abs_le.mp ((spectrum.norm_le_norm_of_mem ht).trans hT)
  let F : C(K, ℝ) := ⟨fun t => f t, hf.comp continuous_subtype_val⟩
  have he {T : H →L[ℂ] H} (hs : IsSelfAdjoint T) (hT : spectrum ℝ T ⊆ K) :
      cfcHomSuperset hs hT F = cfc f T := by
    rw [cfcHomSuperset_apply]
    rw [cfc_apply f T hs hf.continuousOn]; rfl
  have h := cfc_strong_tendsto_on ha hL ht isCompact_Icc
    (fun n => hspec _ ((hc n).trans (le_max_left _ _))) (hspec _ (le_max_right _ _)) F x
  simpa only [he] using h

omit [Nontrivial H] in
/-- Error in replacing a projection by a lower positive cutoff is bounded
by the gap between upper and lower cutoff expectations. -/
private theorem cutoff_error {P F G : H →L[ℂ] H} (hp : IsStarProjection P)
    (hf : 0 ≤ F) (hFP : F ≤ P) (hPG : P ≤ G) (x : H) :
    ‖P x - F x‖ ^ 2 ≤ (inner ℂ x (G x)).re - (inner ℂ x (F x)).re := by
  let D := P - F
  have h₀ : 0 ≤ D := sub_nonneg.mpr hFP
  have h₁ : D ≤ 1 := (sub_le_self P hf).trans hp.le_one
  have hpow : D ^ 2 ≤ D := by simpa only [pow_one] using CStarAlgebra.pow_antitone h₁ h₀ (by decide : 1 ≤ 2)
  have hsq : ‖D x‖ ^ 2 = (inner ℂ x ((D^2) x)).re := by
    have he := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right D x
    change ‖D x‖ ^ 2 = (inner ℂ x ((star D * D) x)).re at he
    simpa only [h₀.isSelfAdjoint.star_eq, sq] using he
  change ‖D x‖ ^ 2 ≤ _
  rw [hsq]
  apply (form_le_of_operator_le hpow x).trans
  have hh := form_le_of_operator_le hPG x
  change (inner ℂ x ((P-F) x)).re ≤ _
  rw [sub_apply, inner_sub_right, Complex.sub_re]; linarith

/-- If the logarithmic limits converge strongly and are uniformly bounded in
operator norm, then at any atom-free threshold the associated orthogonal
projections converge on the chosen vector. -/
theorem radialAtLog_projection_tendsto_on_vector
    (S L : ℕ → H →L[ℂ] H) {T B : H →L[ℂ] H} (hS : ∀ j, IsUnit (S j))
    (hL : ∀ j, IsSelfAdjoint (L j))
    (hseq : ∀ j x, Tendsto (fun n => normalizedLogPower (S j) n x) atTop (𝓝 (L j x)))
    (hC : ∀ j, ∃ C : ℝ, ∀ n, ‖normalizedLogPower (S j) n‖ ≤ C)
    (hT : IsUnit T) (hB : IsSelfAdjoint B)
    (hlim : ∀ x, Tendsto (fun n => normalizedLogPower T n x) atTop (𝓝 (B x)))
    {D : ℝ} (hD : ∀ n, ‖normalizedLogPower T n‖ ≤ D)
    (hs : ∀ x, Tendsto (fun j => L j x) atTop (𝓝 (B x))) {U : ℝ} (hU : ∀ j, ‖L j‖ ≤ U)
    (Ω : H) (a : ℝ) (hno : vacuumSpectralMeasure Ω B hB {a} = 0) :
    Tendsto (fun j => (radialAtLog (S j) a).starProjection Ω) atTop
      (𝓝 ((radialAtLog T a).starProjection Ω)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨b,c,d,e,hbc,hca,had,hde,hgap⟩ := exists_ramp_gap_lt
    (vacuumSpectralMeasure Ω B hB) a hno (sq_pos_of_pos he)
  let f := logCutoffRamp b c
  let g := logCutoffRamp d e
  let F := fun j => cfc f (L j)
  let G := fun j => cfc g (L j)
  let F₀ := cfc f B
  let G₀ := cfc g B
  have hf : Continuous f := continuous_ramp b c
  have hg : Continuous g := continuous_ramp d e
  have hFt : Tendsto (fun j => F j Ω) atTop (𝓝 (F₀ Ω)) := cfc_tendsto_uniform L hL hB hs hU f hf Ω
  have hGt : Tendsto (fun j => G j Ω) atTop (𝓝 (G₀ Ω)) := cfc_tendsto_uniform L hL hB hs hU g hg Ω
  have hadj : Tendsto (fun j => (inner ℂ Ω (G j Ω)).re - (inner ℂ Ω (F j Ω)).re) atTop
      (𝓝 ((inner ℂ Ω (G₀ Ω)).re - (inner ℂ Ω (F₀ Ω)).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hGt)).sub
      (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hFt))
  rw [integral_vacuumSpectralMeasure Ω B hB _ hg, integral_vacuumSpectralMeasure Ω B hB _ hf] at hgap
  have hgap₀ : (inner ℂ Ω (G₀ Ω)).re - (inner ℂ Ω (F₀ Ω)).re < (ε/3)^2 := hgap
  let P₀ := (radialAtLog T a).starProjection
  let P := fun j => (radialAtLog (S j) a).starProjection
  have h0 := radialAtLog_ramp_order hT hB hlim hD hbc hca had hde
  have hF₀ : 0 ≤ F₀ := cfc_nonneg (fun t _ => (ramp_mem b c t).1)
  have herr₀ : dist (P₀ Ω) (F₀ Ω) < ε/3 := by
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp ((cutoff_error isStarProjection_starProjection hF₀ h0.1 h0.2 Ω).trans_lt hgap₀)
  filter_upwards [hadj.eventually_lt_const hgap₀, Metric.tendsto_nhds.mp hFt _ he] with j hj hnear
  obtain ⟨C,hCj⟩ := hC j
  have h := radialAtLog_ramp_order (hS j) (hL j) (hseq j) hCj hbc hca had hde
  have hFj : 0 ≤ F j := cfc_nonneg (fun t _ => (ramp_mem b c t).1)
  have hj' : dist (P j Ω) (F j Ω) < ε/3 := by
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp ((cutoff_error isStarProjection_starProjection hFj h.1 h.2 Ω).trans_lt hj)
  change dist (P j Ω) (P₀ Ω) < ε
  calc
    _ ≤ dist (P j Ω) (F j Ω) + (dist (F j Ω) (F₀ Ω) + dist (F₀ Ω) (P₀ Ω)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε := by rw [dist_comm (F₀ Ω) (P₀ Ω)]; linarith

omit [Nontrivial H] in
/-- The closed radial projection is an element of each ambient von Neumann
algebra containing its operator. -/
theorem radialAtLog_projection_mem {M : VonNeumannAlgebra H} {S : H →L[ℂ] H} (hSM : S ∈ M)
    (a : ℝ) : (radialAtLog S a).starProjection ∈ M := by
  apply projection_mem_of_hyperinvariant hSM isStarProjection_starProjection
  rw [Submodule.range_starProjection]
  intro A hA x hx
  exact mapsTo_radialVectors hA _ hx

/-- For a faithful trace vector the no-atom test on that one vector suffices
for strong projection convergence on every vector of the original representation. -/
theorem radialAtLog_projection_tendsto_strong {M : VonNeumannAlgebra H}
    (S L : ℕ → H →L[ℂ] H) {T B : H →L[ℂ] H} (hSM : ∀ j, S j ∈ M) (hTM : T ∈ M)
    (hS : ∀ j, IsUnit (S j)) (hL : ∀ j, IsSelfAdjoint (L j))
    (hseq : ∀ j x, Tendsto (fun n => normalizedLogPower (S j) n x) atTop (𝓝 (L j x)))
    (hC : ∀ j, ∃ C : ℝ, ∀ n, ‖normalizedLogPower (S j) n‖ ≤ C)
    (hT : IsUnit T) (hB : IsSelfAdjoint B)
    (hlim : ∀ x, Tendsto (fun n => normalizedLogPower T n x) atTop (𝓝 (B x)))
    {D : ℝ} (hD : ∀ n, ‖normalizedLogPower T n‖ ≤ D)
    (hs : ∀ x, Tendsto (fun j => L j x) atTop (𝓝 (B x))) {U : ℝ} (hU : ∀ j, ‖L j‖ ≤ U)
    (Ω : H) (hΩ : IsFaithfulTracialVector M Ω) (a : ℝ) (hno : vacuumSpectralMeasure Ω B hB {a} = 0) :
    ∀ x, Tendsto (fun j => (radialAtLog (S j) a).starProjection x) atTop
      (𝓝 ((radialAtLog T a).starProjection x)) := by
  have h := radialAtLog_projection_tendsto_on_vector S L hS hL hseq hC hT hB hlim hD hs hU Ω a hno
  apply hΩ.strong_tendsto_of_bounded (fun j => radialAtLog_projection_mem (hSM j) a)
    (radialAtLog_projection_mem hTM a) h
  apply Eventually.of_forall
  intro j
  have hp : IsStarProjection (radialAtLog (S j) a).starProjection := isStarProjection_starProjection
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hp.le_one hp.nonneg).trans_eq norm_one

end HaagerupSchultz

import HaagerupSchultz.DiskDimension
import HaagerupSchultz.SpectralTrace

/-!
# A one-sided dimension bound for a radial subspace

The tracial size of the actual radial projection is bounded above by the
asymptotic mass of the singular-value filters at any larger rate. The proof
uses only the Hilbert-space estimates and traciality at a representing vector.
-/

open Filter OAI.Invariant233
open scoped Topology InnerProductSpace NNReal HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

theorem resolventFilter_mem {A : H →L[ℂ] H} (hA : A ∈ M) : resolventFilter A ∈ M := by
  have hd : 1 + star A * A ∈ M := M.add_mem M.one_mem (M.mul_mem (M.toStarSubalgebra.star_mem' hA) hA)
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hB _ hd
  calc
    B * resolventFilter A = (resolventFilter A * (1 + star A * A)) * (B * resolventFilter A) := by
      rw [resolventFilter_mul, one_mul]
    _ = resolventFilter A * (((1 + star A * A) * B) * resolventFilter A) := by simp only [mul_assoc]
    _ = resolventFilter A * (B * ((1 + star A * A) * resolventFilter A)) := by rw [hc, mul_assoc]
    _ = resolventFilter A * B := by rw [mul_resolventFilter, mul_one]

/-- The regularized power cutoff belongs to the same von Neumann algebra as `S`. -/
noncomputable def powerFilterIn {S : H →L[ℂ] H} (hS : S ∈ M) (s : ℝ≥0) (n : ℕ) : M :=
  ⟨powerFilter S s n, resolventFilter_mem (by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact M.toStarSubalgebra.smul_mem (M.pow_mem hS n) _)⟩

private theorem compressed_trace (τ : TracialState M) (p a : M) (hp : p * p = p) :
    τ (p * a * p) = τ (a * p) := by
  rw [mul_assoc, τ.tracial p (a * p), mul_assoc, hp]

private theorem trace_split (τ : TracialState M) (p a : M) (hp : p * p = p) :
    τ a = τ (p * a * p) + τ ((1 - p) * a * (1 - p)) := by
  have hc : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  rw [compressed_trace τ p a hp, compressed_trace τ (1 - p) a hc]
  change _ = τ.toContinuousLinearMap _ + τ.toContinuousLinearMap _
  rw [← map_add, ← mul_add, add_sub_cancel, mul_one]

private theorem inner_compression (p a : H →L[ℂ] H) (hp : IsSelfAdjoint p) (x : H) :
    inner ℂ x ((p * a * p) x) = inner ℂ (p x) (a (p x)) := by
  change inner ℂ x (p (a (p x))) = _
  conv_lhs => arg 3; arg 1; rw [← hp.star_eq]
  exact ContinuousLinearMap.adjoint_inner_right p x _

/-- The filter trace dominates a sequence converging to the radial dimension. -/
theorem radialProjection_filter_trace_lower (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {T : H →L[ℂ] H} (hT : T ∈ M) (z : ℂ) {r s : ℝ≥0} (hrs : r < s) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (τ (radialProjection hT z r)).re) ∧
      ∀ n, f n ≤ (τ (powerFilterIn (M.sub_mem hT (M.toStarSubalgebra.algebraMap_mem z)) s n)).re := by
  let S := T - algebraMap ℂ (H →L[ℂ] H) z
  have hS : S ∈ M := M.sub_mem hT (M.toStarSubalgebra.algebraMap_mem z)
  let p := radialProjection hT z r
  let q := powerFilterIn hS s
  let P : H →L[ℂ] H := p
  have hp : IsStarProjection P := isStarProjection_starProjection
  have hp' : p * p = p := Subtype.ext hp.isIdempotentElem.eq
  have hfix : inner ℂ (P Ω) (P Ω) = τ p := by
    rw [hτ p]
    have h := ContinuousLinearMap.adjoint_inner_right P Ω (P Ω)
    change inner ℂ Ω ((star P * P) Ω) = _ at h
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
    exact h.symm
  have hQ := powerFilter_tendsto_of_mem_radialVectors hrs
    ((radialSubmodule S r).starProjection_apply_mem Ω)
  have hv : Tendsto (fun n => (inner ℂ (P Ω) ((q n : H →L[ℂ] H) (P Ω))).re) atTop (𝓝 (τ p).re) := by
    rw [← hfix]
    exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hQ)
  refine ⟨_, hv, ?_⟩
  intro n
  have he := congrArg Complex.re (trace_split τ p (q n) hp')
  rw [Complex.add_re, hτ (p * q n * p), hτ ((1-p) * q n * (1-p))] at he
  change (τ (q n)).re = (inner ℂ Ω ((P * (q n : H →L[ℂ] H) * P) Ω)).re +
    (inner ℂ Ω (((1-P) * (q n : H →L[ℂ] H) * (1-P)) Ω)).re at he
  rw [inner_compression _ _ hp.isSelfAdjoint, inner_compression _ _ ((IsSelfAdjoint.one _).sub hp.isSelfAdjoint)] at he
  rw [show (τ (powerFilterIn _ s n)).re = _ from he]
  apply le_add_of_nonneg_right
  let v := (1-P) Ω
  change 0 ≤ (inner ℂ v (powerFilter S s n v)).re
  have hr := resolventFilter_energy (((s : ℝ)^n)⁻¹ • S^n) v
  rw [show (inner ℂ v (powerFilter S s n v)).re = (inner ℂ (powerFilter S s n v) v).re from
    inner_re_symm (𝕜 := ℂ) _ _, show (inner ℂ (powerFilter S s n v) v).re = _ from hr]
  positivity

/-- For any trace represented by `Ω`, the limiting scalar singular-value mass
at `s` bounds the radial dimension at `r < s` from above. -/
theorem radialProjection_trace_le_of_powerFilter_tendsto (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {T : H →L[ℂ] H} (hT : T ∈ M) (z : ℂ) {r s : ℝ≥0} (hrs : r < s)
    {m : ℝ} (hm : Tendsto (fun n => (τ (powerFilterIn
      (M.sub_mem hT (M.toStarSubalgebra.algebraMap_mem z)) s n)).re) atTop (𝓝 m)) :
    (τ (radialProjection hT z r)).re ≤ m := by
  obtain ⟨_, hf, hle⟩ := radialProjection_filter_trace_lower τ Ω hτ hT z hrs
  exact le_of_tendsto_of_tendsto' hf hm hle

end HaagerupSchultz

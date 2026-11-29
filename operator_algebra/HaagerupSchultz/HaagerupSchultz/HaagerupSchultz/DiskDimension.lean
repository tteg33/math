import HaagerupSchultz.Radial
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic.Linarith

/-!
# Resolvent tests for the radial subspace

For a bounded operator `S`, define `Qₙ(s) = (1 + (s⁻ⁿ Sⁿ)* (s⁻ⁿ Sⁿ))⁻¹`.
The two estimates for this positive contraction turn the approximating-vector
definition of the inner radial subspace into a test involving only `Qₙ(s)`.
-/

open Filter Asymptotics
open scoped Topology NNReal InnerProductSpace

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded regularized inverse associated with the positive operator `A* A`. -/
noncomputable def resolventFilter (A : H →L[ℂ] H) : H →L[ℂ] H := Ring.inverse (1 + star A * A)

private theorem filterDen_isUnit (A : H →L[ℂ] H) : IsUnit (1 + star A * A) :=
  (isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg A)).isUnit

theorem mul_resolventFilter (A : H →L[ℂ] H) :
    (1 + star A * A) * resolventFilter A = 1 := Ring.mul_inverse_cancel _ (filterDen_isUnit A)

theorem resolventFilter_mul (A : H →L[ℂ] H) :
    resolventFilter A * (1 + star A * A) = 1 := Ring.inverse_mul_cancel _ (filterDen_isUnit A)

private theorem resolventFilter_equation (A : H →L[ℂ] H) (x : H) :
    resolventFilter A x + A.adjoint (A (resolventFilter A x)) = x :=
  congrArg (fun B : H →L[ℂ] H => B x) (mul_resolventFilter A)

theorem resolventFilter_energy (A : H →L[ℂ] H) (x : H) :
    (inner ℂ (resolventFilter A x) x).re = ‖resolventFilter A x‖ ^ 2 + ‖A (resolventFilter A x)‖ ^ 2 := by
  conv_lhs => arg 1; arg 3; rw [← resolventFilter_equation A x]
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, Complex.add_re]
  exact congrArg₂ (· + ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _) (inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- Both the filtered vector and its image under `A` have norm at most `‖x‖`. -/
theorem resolventFilter_bounds (A : H →L[ℂ] H) (x : H) :
    ‖resolventFilter A x‖ ≤ ‖x‖ ∧ ‖A (resolventFilter A x)‖ ≤ ‖x‖ := by
  have h := re_inner_le_norm (𝕜 := ℂ) (resolventFilter A x) x
  change (inner ℂ _ _).re ≤ _ at h
  rw [resolventFilter_energy] at h
  constructor
  · by_contra! hgt
    have hpos := (norm_nonneg x).trans_lt hgt
    nlinarith [mul_pos hpos (sub_pos.mpr hgt), sq_nonneg ‖A (resolventFilter A x)‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg (‖resolventFilter A x‖ - ‖x‖ / 2), sq_nonneg ‖x‖]

/-- The residual is controlled by the unfiltered image. -/
theorem resolventFilter_residual_le (A : H →L[ℂ] H) (x : H) :
    ‖x - resolventFilter A x‖ ≤ ‖A x‖ := by
  let y := resolventFilter A x
  have hr : x - y = A.adjoint (A y) := by
    rw [← resolventFilter_equation A x]; dsimp [y]; abel
  have he : ‖x-y‖ ^ 2 + ‖A y‖ ^ 2 = (inner ℂ (A x) (A y)).re := by
    have hi := congrArg (fun v => (inner ℂ (x - y) v).re) hr
    change (inner ℂ (x-y) (x-y)).re = (inner ℂ (x-y) (A.adjoint (A y))).re at hi
    rw [show (inner ℂ (x-y) (x-y)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _, ContinuousLinearMap.adjoint_inner_right, map_sub,
      inner_sub_left, Complex.sub_re, show (inner ℂ (A y) (A y)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hi
    linarith
  have hb := re_inner_le_norm (𝕜 := ℂ) (A x) (A y)
  change (inner ℂ _ _).re ≤ _ at hb
  rw [← he] at hb
  change ‖x - y‖ ≤ ‖A x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg (‖A y‖ - ‖A x‖ / 2), sq_nonneg ‖A x‖]

/-- The `n`th singular-value cutoff for powers of `S` at a positive rate `s`. -/
noncomputable def powerFilter (S : H →L[ℂ] H) (s : ℝ≥0) (n : ℕ) : H →L[ℂ] H :=
  resolventFilter (((s : ℝ) ^ n)⁻¹ • (S ^ n))

private theorem powerFilter_bound (S : H →L[ℂ] H) {s : ℝ≥0} (hs : 0 < s) (n : ℕ) (x : H) :
    ‖(S ^ n) (powerFilter S s n x)‖ ≤ (s : ℝ) ^ n * ‖x‖ := by
  have hs' : (0 : ℝ) < (s : ℝ) ^ n := pow_pos (show (0 : ℝ) < s from hs) n
  have hb := (resolventFilter_bounds (((s : ℝ) ^ n)⁻¹ • (S ^ n)) x).2
  change ‖((s : ℝ) ^ n)⁻¹ • (S ^ n) (powerFilter S s n x)‖ ≤ ‖x‖ at hb
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs'.le), ← div_eq_inv_mul] at hb
  simpa only [mul_comm] using (div_le_iff₀ hs').mp hb

/-- A strong limit of the regularized cutoffs lies in the actual radial subspace. -/
theorem mem_radialVectors_of_powerFilter_tendsto (S : H →L[ℂ] H) {s : ℝ≥0} (hs : 0 < s)
    {x y : H} (hy : Tendsto (fun n => powerFilter S s n x) atTop (𝓝 y)) :
    y ∈ radialVectors S s := by
  refine ⟨_, hy, fun t ht => Asymptotics.isBigO_iff.mpr ⟨‖x‖, ?_⟩⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg (pow_nonneg (s.coe_nonneg.trans ht.le) n)]
  exact (powerFilter_bound S hs n x).trans <| by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.coe_nonneg ht.le n) (norm_nonneg x)

/-- On each vector of `E(S,r)`, filters at every strictly larger cutoff converge
strongly to the identity. The estimates allow the approximating vector to vary with `n`. -/
theorem powerFilter_tendsto_of_mem_radialVectors {S : H →L[ℂ] H} {r s : ℝ≥0}
    (hrs : r < s) {x : H} (hx : x ∈ radialVectors S r) :
    Tendsto (fun n => powerFilter S s n x) atTop (𝓝 x) := by
  obtain ⟨u, hu, hg⟩ := hx
  obtain ⟨t, hrt, hts⟩ := exists_between (show (r : ℝ) < s from hrs)
  have h0 := ((hg t hrt).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r.coe_nonneg.trans hrt.le) hts)).tendsto_inv_smul_nhds_zero
  have hA := tendsto_zero_iff_norm_tendsto_zero.mp h0
  have hu' := tendsto_iff_dist_tendsto_zero.mp hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (show Tendsto (fun n => dist (u n) x + (‖((s : ℝ) ^ n)⁻¹ • (S ^ n) (u n)‖ + dist (u n) x))
        atTop (𝓝 0) from by simpa using hu'.add (hA.add hu'))
  let A := ((s : ℝ) ^ n)⁻¹ • (S ^ n)
  let Q := resolventFilter A
  change dist (Q x) x ≤ _
  have h₁ : dist (Q x) (Q (u n)) ≤ dist (u n) x := by
    rw [dist_comm (u n) x, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (resolventFilter_bounds A _).1
  have h₂ : dist (Q (u n)) (u n) ≤ ‖A (u n)‖ := by
    rw [dist_comm, dist_eq_norm]; exact resolventFilter_residual_le A _
  exact (dist_triangle (Q x) (Q (u n)) x).trans (add_le_add h₁
    ((dist_triangle (Q (u n)) (u n) x).trans (add_le_add h₂ le_rfl)))

/-- Characterization of the true radial space in terms of singular-value filters. -/
theorem mem_radialVectors_iff_powerFilter_tendsto (S : H →L[ℂ] H) (r : ℝ≥0) (x : H) :
    x ∈ radialVectors S r ↔ ∀ s : ℝ≥0, r < s →
      Tendsto (fun n => powerFilter S s n x) atTop (𝓝 x) := by
  refine ⟨fun hx s hs => powerFilter_tendsto_of_mem_radialVectors hs hx, ?_⟩
  intro h
  rw [radialVectors_eq_iInter]
  exact Set.mem_iInter.mpr fun s => Set.mem_iInter.mpr fun hs =>
    mem_radialVectors_of_powerFilter_tendsto S ((show (0 : ℝ≥0) ≤ r from bot_le).trans_lt hs) (h s hs)

/-- A single vector tested at two rates certifies that the explicitly constructed
radial subspace of the translate is nonzero and proper. -/
theorem nontrivial_radialSubmodule_of_powerFilter (T : H →L[ℂ] H) (z : ℂ)
    (s t : ℝ≥0) (hs : 0 < s) (hst : s < t) (x : H)
    (hC : CauchySeq (fun n => powerFilter (T - algebraMap ℂ _ z) s n x))
    (h₀ : ¬ Tendsto (fun n => powerFilter (T - algebraMap ℂ _ z) s n x) atTop (𝓝 0))
    (h₁ : ¬ Tendsto (fun n => powerFilter (T - algebraMap ℂ _ z) t n x) atTop (𝓝 x)) :
    let K := radialSubmodule (T - algebraMap ℂ _ z) s
    IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ Hyperinvariant T K := by
  let S := T - algebraMap ℂ (H →L[ℂ] H) z
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hC
  have hm := mem_radialVectors_of_powerFilter_tendsto S hs hy
  refine ⟨radialVectors_isClosed S s, ?_, ?_, radialSubmodule_hyperinvariant T z s⟩
  · intro hbot
    change y ∈ radialSubmodule S s at hm
    rw [show radialSubmodule S s = ⊥ from hbot] at hm
    have hzero : y = 0 := (Submodule.mem_bot ℂ).mp hm
    exact h₀ (hzero ▸ hy)
  · intro htop
    apply h₁ (powerFilter_tendsto_of_mem_radialVectors hst ?_)
    change x ∈ radialSubmodule S s
    rw [show radialSubmodule S s = ⊤ from htop]; exact Submodule.mem_top

end HaagerupSchultz

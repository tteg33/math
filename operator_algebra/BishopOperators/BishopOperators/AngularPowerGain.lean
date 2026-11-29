import BishopOperators.AngularStopLoss
import BishopOperators.BrownRotationProduct
import BishopOperators.BrownRotationExterior
import BishopOperators.BrownStopLossUpper
import HaagerupSchultz.ShiftedRoots

/-! A rotation of each set of polynomial roots captures at least the angular
mean of the logarithmic determinant. This gives a finite-power lower bound
for each stop-loss threshold. -/

noncomputable section

open Real MeasureTheory Set Filter HaagerupSchultz OAI.Invariant233 Polynomial
open scoped ENNReal Topology

namespace BishopOperators

private theorem circleAverage_mul_unit (f : ℂ → ℝ) (r : ℝ) {q : ℂ} (hq : ‖q‖ = 1) :
    circleAverage (fun w => f (w*q)) 0 r = circleAverage f 0 r := by
  rw [circleAverage_def, circleAverage_eq_integral_add (Complex.arg q)]
  have hq' : Complex.exp ((q.arg : ℂ)*Complex.I) = q := by
    simpa [hq] using Complex.norm_mul_exp_arg_mul_I q
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp [circleMap, add_mul, Complex.exp_add, hq', mul_assoc]

private theorem exists_rotation_sum_ge {f : ℂ → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (q : ℕ → ℂ) (hq : ∀ k, ‖q k‖ = 1) :
    ∃ b : ℂ, ‖b‖ = r ∧ (n:ℝ) * circleAverage f 0 r ≤ ∑ k ∈ Finset.range n, f (b*q k) := by
  let g (w : ℂ) := ∑ k ∈ Finset.range n, f (w*q k)
  have hg : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨b, hb, hmax⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr) hg.continuousOn
  refine ⟨b, mem_sphere_zero_iff_norm.mp hb, ?_⟩
  calc
    _ = circleAverage g 0 r := by
      dsimp [g]
      rw [circleAverage_fun_sum]
      · simp [circleAverage_mul_unit f r (hq _)]
      · intro k _
        exact (hf.comp (continuous_id.mul continuous_const)).continuousOn.circleIntegrable'
    _ ≤ _ := circleAverage_mono_on_of_le_circle hg.continuousOn.circleIntegrable' fun w hw =>
      isMaxOn_iff.mp hmax w (by simpa [abs_of_nonneg hr] using hw)

private def rootGenerator (n : ℕ) : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/n)

private theorem shifted_pow_factorization {n : ℕ} (hn : 0<n) (b : ℂ) :
    (X : ℂ[X])^n - C (b^n) = ∏ k ∈ Finset.range n, (X - C (b*rootGenerator n^k)) := by
  classical
  let p : ℂ[X] := X^n - C (b^n)
  have hroots := (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_eq (show b^n=b^n by rfl)
  change p = _
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic (monic_X_pow_sub_C _ hn.ne')]
  change ((nthRoots n (b^n)).map (X-C ·)).prod = _
  rw [hroots, Multiset.map_map]
  simp only [rootGenerator, mul_comm b]
  rfl

private theorem determinant_polynomial_prod_ge {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (τ : TracialState A) (S : A) (s : Finset ℕ) (f : ℕ → ℂ[X]) :
    ∏ k ∈ s, fugledeKadisonDeterminant τ (aeval S (f k)) ≤
      fugledeKadisonDeterminant τ (aeval S (∏ k ∈ s, f k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one]
    rw [fugledeKadisonDeterminant_of_isUnit τ _ isUnit_one]
    simp [CFC.log_one]
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, map_mul]
    exact (mul_le_mul_right ih _).trans (determinant_mul_ge τ _ _)

/-- A single phase per power attains the Brown-circle lower bound for the
trace of the positive part of the normalized logarithmic singular value. -/
theorem exists_phase_stopLoss_determinant_ge {A : Type*} [CStarAlgebra A]
    (τ : TracialState A) (T : A) {R : ℝ} (hR : 0<R)
    (hdet : ∀ u : ℂ, fugledeKadisonDeterminant τ (T - algebraMap ℂ A u) =
      ENNReal.ofReal (max R ‖u‖)) (z : ℂ) (t : ℝ) {n : ℕ} (hn : 0<n) :
    ∃ c : ℂ, ‖c‖ = Real.exp (-(n:ℝ)*t) ∧
      ENNReal.ofReal (Real.exp ((n:ℝ) * ∫ w, max (Real.log ‖w-z‖ - t) 0 ∂angularProbability R)) ≤
      fugledeKadisonDeterminant τ (1 + c • (T-algebraMap ℂ A z)^n) := by
  let : Nontrivial A := nontrivial_of_tracialState τ
  let S : A := T - algebraMap ℂ A z
  let f (w : ℂ) := Real.log (max R ‖z+w‖)
  have hf : Continuous f := by
    exact (continuous_const.max (continuous_const.add continuous_id).norm).log
      (fun _ => (hR.trans_le (le_max_left _ _)).ne')
  have hq : ‖rootGenerator n‖ = 1 := (Complex.isPrimitiveRoot_exp n hn.ne').norm'_eq_one hn.ne'
  obtain ⟨b, hb, hsum⟩ := exists_rotation_sum_ge hf (Real.exp_pos t).le n
    (fun k => rootGenerator n^k) (by intro k; simp [norm_pow, hq])
  let c := -(b^n)⁻¹
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hb ▸ Real.exp_pos t)
  have hc : ‖c‖ = Real.exp (-(n:ℝ)*t) := by
    rw [show ‖c‖ = (‖b‖^n)⁻¹ by simp [c, norm_inv, norm_pow], hb,
      ← Real.exp_nat_mul, neg_mul, Real.exp_neg]
  refine ⟨c, hc, ?_⟩
  have hscalar : c • (S^n - algebraMap ℂ A (b^n)) = 1 + c • S^n := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul]
    simp [c, hb0, add_comm, sub_eq_add_neg]
  have hprod := determinant_polynomial_prod_ge τ S (Finset.range n)
    (fun k => X-C (b*rootGenerator n^k))
  rw [← shifted_pow_factorization hn b] at hprod
  simp only [map_sub, aeval_X, aeval_C, map_pow] at hprod
  have hshift (u : ℂ) : fugledeKadisonDeterminant τ (S - algebraMap ℂ A u) =
      ENNReal.ofReal (max R ‖z+u‖) := by
    dsimp [S]
    rw [sub_sub, ← map_add, hdet]
  rw [← map_pow] at hprod
  simp_rw [hshift] at hprod
  have hexp : ENNReal.ofReal (Real.exp ((n:ℝ)*circleAverage f 0 (Real.exp t))) ≤
      fugledeKadisonDeterminant τ (S^n - algebraMap ℂ A (b^n)) := by
    apply le_trans _ hprod
    have h := Real.exp_le_exp.mpr hsum
    rw [Real.exp_sum] at h
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => hR.le.trans (le_max_left R ‖z+b*rootGenerator n^k‖))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [f, Real.exp_log (hR.trans_le (le_max_left R _))] using h
  change _ ≤ fugledeKadisonDeterminant τ (1+c•S^n)
  rw [← hscalar, fugledeKadisonDeterminant_smul, hc, angular_stopLoss_eq hR z t,
    angularProbability_integral _ _ hf.measurable]
  rw [show (n:ℝ)*(circleAverage f 0 (Real.exp t)-t) =
    -(n:ℝ)*t + (n:ℝ)*circleAverage f 0 (Real.exp t) by ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  gcongr

/-- The Brown stop-loss transform is bounded by that of the strong logarithmic
power limit. This estimate holds simultaneously at all real thresholds. -/
theorem angular_stopLoss_le_limit_trace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (τ : TracialState M) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hτ : ∀ X : M, τ X = inner ℂ Ω ((X : H →L[ℂ] H) Ω))
    (T : M) {R : ℝ} (hR : 0 < R) (hdet : ∀ u : ℂ,
      fugledeKadisonDeterminant τ (T - algebraMap ℂ M u) = ENNReal.ofReal (max R ‖u‖))
    (z : ℂ) (hu : IsUnit ((T-algebraMap ℂ M z : M) : H →L[ℂ] H))
    (L : H →L[ℂ] H) (hL : IsSelfAdjoint L)
    (hconv : ∀ x, Tendsto (fun n => normalizedLogPower ((T-algebraMap ℂ M z : M) : H →L[ℂ] H) n x)
      atTop (𝓝 (L x))) {C : ℝ}
    (hC : ∀ n, ‖normalizedLogPower ((T-algebraMap ℂ M z : M) : H →L[ℂ] H) n‖ ≤ C)
    (t : ℝ) : (∫ w, max (log ‖w-z‖ - t) 0 ∂angularProbability R) ≤
      (vectorTrace Ω (cfc (fun x : ℝ => max (x-t) 0) L)).re :=
  stopLoss_le_of_phase_determinant_lower τ Ω hΩ hτ _ hu L hL hconv hC t _
    (fun _ hn => exists_phase_stopLoss_determinant_ge τ T hR hdet z t hn)

end BishopOperators

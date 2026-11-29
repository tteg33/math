import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The expected excess above a threshold determines the distribution of a bounded
real random variable. Ordering these expectations, with equal first moments and
a reverse inequality on second moments, already forces equality at every threshold. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace HaagerupSchultz

/-- The expectation of the amount by which a real random variable exceeds a threshold. -/
def stopLoss {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (f x - t) 0 ∂μ

private theorem hinge_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} [IsFiniteMeasure μ] (hf : Integrable f μ) (t : ℝ) :
    Integrable (fun x => max (f x - t) 0) μ :=
  (hf.sub (integrable_const t)).sup (integrable_zero _ _ _)

theorem continuous_stopLoss {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) : Continuous (stopLoss μ f) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro t s
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, stopLoss]
  rw [← integral_sub (hinge_integrable hf _) (hinge_integrable hf _)]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := |t - s|)
    (f := fun x => max (f x - t) 0 - max (f x - s) 0) (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> rcases le_total t (f x) with ht | ht <;>
        rcases le_total s (f x) with hs | hs <;>
        simp only [max_eq_left (sub_nonneg.mpr ht), max_eq_right (sub_nonpos.mpr ht),
          max_eq_left (sub_nonneg.mpr hs), max_eq_right (sub_nonpos.mpr hs)] <;>
        linarith [le_abs_self (t-s), neg_le_abs (t-s)]))
  simpa using h

private theorem integral_hinge {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    ∫ t in l..u, max (x-t) 0 = (x-l)^2 / 2 := by
  have hc : Continuous (fun t : ℝ => max (x-t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable l x)
    (hc.intervalIntegrable x u)]
  have h₁ : (∫ t in l..x, max (x-t) 0) = ∫ t in l..x, x-t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    exact fun t ht => max_eq_left (sub_nonneg.mpr ht.2)
  have h₂ : (∫ t in x..u, max (x-t) 0) = ∫ _t in x..u, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    exact fun t ht => max_eq_right (sub_nonpos.mpr ht.1)
  rw [h₁, h₂, intervalIntegral.integral_sub (f := fun _ : ℝ => x) (g := fun t : ℝ => t)
    (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..), integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero]
  ring

private theorem integral_stopLoss {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hm : Measurable f) {l u : ℝ} (hlu : l ≤ u)
    (hb : ∀ᵐ x ∂μ, f x ∈ Icc l u) :
    (∫ t in l..u, stopLoss μ f t) = ∫ x, (f x-l)^2 / 2 ∂μ := by
  let ν := volume.restrict (Ioc l u)
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hi : Integrable (fun p : ℝ × X => max (f p.2 - p.1) 0) (ν.prod μ) := by
    apply Integrable.of_bound (by fun_prop) (u-l)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc),
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).tendsto_ae.eventually hb] with p ht hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_sub hx.2 ht.1.le) (sub_nonneg.mpr hlu)
  rw [intervalIntegral.integral_of_le hlu]
  change (∫ t, ∫ x, max (f x-t) 0 ∂μ ∂ν) = _
  rw [integral_integral_swap (f := fun t x => max (f x-t) 0) hi]
  apply integral_congr_ae
  filter_upwards [hb] with x hx
  exact (intervalIntegral.integral_of_le hlu).symm.trans (integral_hinge hx.1 hx.2)

private theorem integrable_ae_bounds {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsProbabilityMeasure m]
      {l u : ℝ} {k : Z → ℝ} (hk : Measurable k) (hb' : ∀ᵐ z ∂m, k z ∈ Icc l u) : Integrable k m := by
    apply Integrable.of_bound hk.aestronglyMeasurable (max (-l) u)
    filter_upwards [hb'] with z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1, hz.2, le_max_left (-l) u, le_max_right (-l) u]

/-- A quadratic moment fixes a distribution already ordered at every threshold.
The squared integral is needed only about a common lower bound. -/
theorem stopLoss_eq_of_quadratic_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) {l u : ℝ} (hlu : l < u)
    (hb : ∀ᵐ x ∂μ, f x ∈ Icc l u) (hc : ∀ᵐ y ∂ν, g y ∈ Icc l u)
    (horder : ∀ t, stopLoss μ f t ≤ stopLoss ν g t)
    (hquad : (∫ y, (g y-l)^2 / 2 ∂ν) ≤ ∫ x, (f x-l)^2 / 2 ∂μ)
    {t : ℝ} (ht : t ∈ Icc l u) : stopLoss μ f t = stopLoss ν g t := by
  apply le_antisymm (horder t)
  by_contra! hl
  have hs := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlu
    (continuous_stopLoss (integrable_ae_bounds hf hb)).continuousOn
    (continuous_stopLoss (integrable_ae_bounds hg hc)).continuousOn
    (fun s _ => horder s) ⟨t, ht, hl⟩
  rw [integral_stopLoss hf hlu.le hb, integral_stopLoss hg hlu.le hc] at hs
  exact hs.not_ge hquad

private theorem shifted_quadratic_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => (f x)^2) μ) (l : ℝ) :
    (∫ x, (f x-l)^2 / 2 ∂μ) = ((∫ x, (f x)^2 ∂μ) - 2*l*(∫ x, f x ∂μ) + l^2) / 2 := by
  simp_rw [show ∀ x, (f x-l)^2 = (f x)^2 - 2*l*f x + l^2 by intro x; ring]
  rw [integral_div, integral_add (f := fun x => (f x)^2-2*l*f x) (g := fun _ => l^2) (hf2.sub (hf.const_mul (2*l))) (integrable_const _),
    integral_sub (f := fun x => (f x)^2) (g := fun x => 2*l*f x) hf2 (hf.const_mul _), integral_const_mul]
  simp

/-- Convex order and the reverse second-moment bound force equality of all expected
excesses, including thresholds outside the common essential bounds. -/
theorem stopLoss_eq_of_moments {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) {K : ℝ}
    (hb : ∀ᵐ x ∂μ, |f x| ≤ K) (hc : ∀ᵐ y ∂ν, |g y| ≤ K)
    (horder : ∀ t, stopLoss μ f t ≤ stopLoss ν g t)
    (hmean : (∫ x, f x ∂μ) = ∫ y, g y ∂ν)
    (henergy : (∫ y, (g y)^2 ∂ν) ≤ ∫ x, (f x)^2 ∂μ) (t : ℝ) :
    stopLoss μ f t = stopLoss ν g t := by
  let B := max K |t| + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right K |t|, abs_nonneg t]
  have hKB : K ≤ B := by dsimp [B]; linarith [le_max_left K |t|]
  have bounds_aux (x : ℝ) (hx : |x| ≤ K) : x ∈ Icc (-B) B := abs_le.mp (hx.trans hKB)
  have hfb := hb.mono (fun x hx => bounds_aux (f x) hx)
  have hgb := hc.mono (fun y hy => bounds_aux (g y) hy)
  have hi := integrable_ae_bounds hf hfb
  have hj := integrable_ae_bounds hg hgb
  have his : Integrable (fun x => (f x)^2) μ := by
    simpa [pow_two] using hi.bdd_mul hf.aestronglyMeasurable hb
  have hjs : Integrable (fun y => (g y)^2) ν := by
    simpa [pow_two] using hj.bdd_mul hg.aestronglyMeasurable hc
  apply stopLoss_eq_of_quadratic_bound hf hg (neg_lt_self hB) hfb hgb horder
  · rw [shifted_quadratic_integral hj hjs, shifted_quadratic_integral hi his, hmean]
    linarith
  · apply abs_le.mp
    dsimp [B]
    linarith [le_max_right K |t|]

end HaagerupSchultz

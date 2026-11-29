import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

/-!
# Selecting a Borel set of Brown mass one half

A rotation invariant finite measure on the complex plane charges the real axis only at
the origin. For a probability measure with finite negative logarithmic moment, the
open upper half-plane consequently has mass exactly one half. These statements apply
to any measure on the plane, independently of its origin as a Brown measure.
-/

open Set MeasureTheory
open scoped ENNReal

namespace HaagerupSchultz

/-- Invariance under multiplication by each complex scalar of modulus one. -/
def RotationInvariant (μ : Measure ℂ) : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 → MeasurePreserving (fun z : ℂ => c * z) μ μ

/-- The open upper half-plane, viewed as a Borel subset of the complex plane. -/
def upperHalfPlane : Set ℂ := {z | 0 < z.im}

theorem measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane :=
  (isOpen_lt continuous_const Complex.continuous_im).measurableSet

private def puncturedAxis : Set ℂ := {z | z.im = 0} \ {0}

private theorem measurableSet_puncturedAxis : MeasurableSet puncturedAxis :=
  (isClosed_eq Complex.continuous_im continuous_const).measurableSet.diff
    (measurableSet_singleton 0)

private def direction (n : ℕ) : ℂ := ⟨1, n⟩

private theorem direction_ne_zero (n : ℕ) : direction n ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [direction] at this

private noncomputable def rotation (n : ℕ) : ℂ := direction n / (‖direction n‖ : ℂ)

private theorem norm_rotation (n : ℕ) : ‖rotation n‖ = 1 := by
  have hn : ‖direction n‖ ≠ 0 := norm_ne_zero_iff.mpr (direction_ne_zero n)
  simp [rotation, Complex.norm_real, hn]

private theorem mem_rotatedAxis (n : ℕ) (z : ℂ) :
    rotation n * z ∈ puncturedAxis ↔ z.im + (n : ℝ) * z.re = 0 ∧ z ≠ 0 := by
  have hn : ‖direction n‖ ≠ 0 := norm_ne_zero_iff.mpr (direction_ne_zero n)
  have hr : rotation n ≠ 0 := by
    intro h
    simpa [h] using norm_rotation n
  have him : (rotation n * z).im = (z.im + (n : ℝ) * z.re) / ‖direction n‖ := by
    rw [rotation, div_mul_eq_mul_div, Complex.div_ofReal_im]
    simp [direction, Complex.mul_im]
  change (rotation n * z).im = 0 ∧ rotation n * z ≠ 0 ↔ _
  simp [him, hn, hr]

/-- The real axis away from zero has zero mass. Distinct natural slopes provide a
countable disjoint family of rotated copies, each having the same mass. -/
theorem puncturedRealAxis_null (μ : Measure ℂ) [IsFiniteMeasure μ] (hrot : RotationInvariant μ) :
    μ ({z : ℂ | z.im = 0} \ {0}) = 0 := by
  change μ puncturedAxis = 0
  let S (n : ℕ) := (fun z : ℂ => rotation n * z) ⁻¹' puncturedAxis
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (hrot _ (norm_rotation n)).measurable measurableSet_puncturedAxis
  have heq (n : ℕ) : μ (S n) = μ puncturedAxis :=
    (hrot _ (norm_rotation n)).measure_preimage measurableSet_puncturedAxis.nullMeasurableSet
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨ei, hne⟩ := (mem_rotatedAxis i z).mp hi
    obtain ⟨ej, _⟩ := (mem_rotatedAxis j z).mp hj
    have hsub : ((i : ℝ) - (j : ℝ)) * z.re = 0 := by
      rw [sub_mul]
      linarith
    have hij' : (i : ℝ) ≠ (j : ℝ) := by exact_mod_cast hij
    have hzre := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij')
    have hzim : z.im = 0 := by simpa [hzre] using ei
    exact hne (Complex.ext hzre hzim)
  by_contra hpos
  apply measure_ne_top μ (⋃ n, S n)
  calc
    μ (⋃ n, S n) = ∑' n, μ (S n) := measure_iUnion hdis hS
    _ = ∑' _ : ℕ, μ puncturedAxis := tsum_congr heq
    _ = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hpos

/-- A rotation invariant probability measure without an atom at zero assigns mass
one half to the open upper half-plane. -/
theorem upperHalfPlane_mass (μ : Measure ℂ) [IsProbabilityMeasure μ] (hrot : RotationInvariant μ)
    (hzero : μ ({0} : Set ℂ) = 0) : μ upperHalfPlane = 1 / 2 := by
  let lower : Set ℂ := {z | z.im < 0}
  have hl : MeasurableSet lower := (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hpre : (fun z : ℂ => (-1) * z) ⁻¹' upperHalfPlane = lower := by
    ext z
    simp [upperHalfPlane, lower]
  have heq : μ lower = μ upperHalfPlane := by
    rw [← hpre]
    exact (hrot (-1) (by simp)).measure_preimage measurableSet_upperHalfPlane.nullMeasurableSet
  have hdis : Disjoint upperHalfPlane lower := by
    apply Set.disjoint_left.mpr
    intro z hu hlower
    change 0 < z.im at hu
    change z.im < 0 at hlower
    exact lt_asymm hu hlower
  have hcover : (upperHalfPlane ∪ lower)ᶜ ⊆ ({z : ℂ | z.im = 0} \ {0}) ∪ {0} := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inr hz0
    · apply Or.inl
      change z.im = 0 ∧ z ≠ 0
      change ¬(0 < z.im ∨ z.im < 0) at hz
      exact ⟨le_antisymm (le_of_not_gt fun h => hz (Or.inl h))
        (le_of_not_gt fun h => hz (Or.inr h)), hz0⟩
  have hcom := measure_mono_null hcover (measure_union_null (puncturedRealAxis_null μ hrot) hzero)
  have hsum := measure_add_measure_compl (μ := μ) (measurableSet_upperHalfPlane.union hl)
  rw [hcom, add_zero, measure_univ, measure_union hdis hl, heq] at hsum
  calc
    μ upperHalfPlane = μ upperHalfPlane * 2 / 2 :=
      (ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)).symm
    _ = 1 / 2 := by rw [mul_two, hsum]

/-- The negative part of the logarithm of the radius, extended to infinity at zero. -/
noncomputable def negativeLogRadius (z : ℂ) : ℝ≥0∞ :=
  if z = 0 then ∞ else ENNReal.ofReal (-Real.log ‖z‖)

theorem measurable_negativeLogRadius : Measurable negativeLogRadius :=
  Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm).neg)

/-- Finiteness of the negative logarithmic moment rules out an atom at zero. -/
theorem zeroAtom_of_finiteLogMoment (μ : Measure ℂ)
    (hlog : (∫⁻ z, negativeLogRadius z ∂μ) ≠ ∞) : μ ({0} : Set ℂ) = 0 := by
  apply measure_mono_null _ (measure_eq_top_of_lintegral_ne_top
    measurable_negativeLogRadius.aemeasurable hlog)
  intro z hz
  change z = 0 at hz
  simp [hz, negativeLogRadius]

theorem upperHalfPlane_mass_of_finiteLogMoment (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hrot : RotationInvariant μ) (hlog : (∫⁻ z, negativeLogRadius z ∂μ) ≠ ∞) :
    μ upperHalfPlane = 1 / 2 :=
  upperHalfPlane_mass μ hrot (zeroAtom_of_finiteLogMoment μ hlog)

end HaagerupSchultz

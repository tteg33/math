import HaagerupSchultz.LogPotential

/-! Transporting rotational symmetry of the logarithmic potential to its measure. -/

open Set MeasureTheory

namespace HaagerupSchultz

/-- Uniqueness in the class appearing in the Brown logarithmic-potential definition. -/
def DeterminedByPotential (μ : Measure ℂ) : Prop :=
  ∀ ν : Measure ℂ, IsProbabilityMeasure ν → IsCompact ν.support →
    (∀ z, potentialAt ν z = potentialAt μ z) → ν = μ

/-- If a compactly supported probability is determined by its regularized logarithmic
potential, rotational symmetry of that potential gives rotational symmetry of the measure. -/
theorem rotationInvariant_of_radialPotential (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hs : IsCompact μ.support) (hu : DeterminedByPotential μ)
    (hrad : ∀ c : ℂ, ‖c‖ = 1 → ∀ z : ℂ, potentialAt μ (c * z) = potentialAt μ z) :
    RotationInvariant μ := by
  intro c hc
  let f (z : ℂ) := c * z
  have hf : Continuous f := continuous_const.mul continuous_id
  refine ⟨hf.measurable, hu _ inferInstance ?_ ?_⟩
  · have him : IsCompact (f '' μ.support) := hs.image hf
    apply him.of_isClosed_subset Measure.isClosed_support
    apply Measure.support_subset_of_isClosed him.isClosed
    apply (mem_ae_map_iff hf.measurable.aemeasurable him.measurableSet).mpr
    filter_upwards [μ.support_mem_ae] with z hz using mem_image_of_mem f hz
  · intro w
    have hc0 : c ≠ 0 := by
      intro he
      simp [he] at hc
    have he : c * (w / c) = w := by field_simp
    calc
      potentialAt (μ.map f) w = potentialAt (μ.map f) (c * (w / c)) := by rw [he]
      _ = potentialAt μ (w / c) := potentialAt_map_rotation μ c (w / c) hc
      _ = potentialAt μ w := by rw [← hrad c hc (w / c), he]

end HaagerupSchultz

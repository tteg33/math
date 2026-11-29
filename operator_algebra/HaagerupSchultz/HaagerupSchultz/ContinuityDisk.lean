import HaagerupSchultz.UpperGeometry
import Mathlib.Analysis.Real.Cardinality

/-!
# A disk of intermediate mass with null boundary

Spheres of distinct radii about a fixed center are disjoint, so only countably
many radii carry mass. Any dense set contains a center which separates two
distinct support points by their distances. A radius strictly between the
distances can therefore be chosen outside the exceptional set.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace HaagerupSchultz

/-- At any fixed center only countably many boundary circles carry positive mass. -/
theorem countable_positive_spheres (μ : Measure ℂ) [SFinite μ] (z : ℂ) :
    {r : ℝ | 0 < μ (sphere z r)}.Countable :=
  Measure.countable_meas_level_set_pos (g := fun x => dist x z) (by fun_prop)

/-- A probability with nontrivial support admits a positive-radius closed disk
of strictly intermediate mass and zero boundary mass. Its center can be
chosen in any prescribed dense subset of the plane. -/
theorem exists_continuity_disk_of_dense (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hs : μ.support.Nontrivial) {D : Set ℂ} (hD : Dense D) :
    ∃ z ∈ D, ∃ r : ℝ≥0, 0 < r ∧ 0 < μ (closedBall z (r : ℝ)) ∧
      μ (closedBall z (r : ℝ)) < 1 ∧ μ (sphere z (r : ℝ)) = 0 := by
  obtain ⟨a, ha, b, hb, hne⟩ := hs
  have hd := dist_pos.mpr hne
  obtain ⟨z, hz, haz⟩ := hD.exists_dist_lt a (half_pos hd)
  have hab : dist a z < dist b z := by
    linarith [dist_triangle a z b, dist_comm z b]
  obtain ⟨r, hr, hrzero⟩ : ∃ r ∈ Ioo (dist a z) (dist b z), μ (sphere z r) = 0 := by
    by_contra! he
    have hsub : Ioo (dist a z) (dist b z) ⊆ {r : ℝ | 0 < μ (sphere z r)} :=
      fun r hr => bot_lt_iff_ne_bot.mpr (he r hr)
    exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((countable_positive_spheres μ z).mono hsub))
  have hp := lt_of_le_of_lt (dist_nonneg (x := a) (y := z)) hr.1
  refine ⟨z, hz, ⟨r, hp.le⟩, hp, ?_, ?_, hrzero⟩
  · apply (Measure.mem_support_iff_forall _).1 ha
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 hr.1)) ball_subset_closedBall
  · have hbc : b ∈ (closedBall z r)ᶜ := by simpa [mem_closedBall] using hr.2
    have hm := (Measure.mem_support_iff_forall _).1 hb _ (isClosed_closedBall.isOpen_compl.mem_nhds hbc)
    rw [measure_compl isClosed_closedBall.measurableSet (measure_ne_top _ _), measure_univ] at hm
    exact tsub_pos_iff_lt.mp hm

/-- A probability with nontrivial support has a closed continuity disk of
strictly intermediate mass. -/
theorem exists_continuity_disk (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hs : μ.support.Nontrivial) :
    ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ 0 < μ (closedBall z (r : ℝ)) ∧
      μ (closedBall z (r : ℝ)) < 1 ∧ μ (sphere z (r : ℝ)) = 0 := by
  obtain ⟨z, _, r, h⟩ := exists_continuity_disk_of_dense μ hs (D := univ) dense_univ
  exact ⟨z, r, h⟩

end HaagerupSchultz

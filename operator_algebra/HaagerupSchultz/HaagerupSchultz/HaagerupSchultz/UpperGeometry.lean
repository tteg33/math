import HaagerupSchultz.BrownMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Continuity

/-! Closed disks strictly inside the open upper half-plane. -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HaagerupSchultz

/-- A single closed disk already has strictly intermediate mass when the open
upper half-plane has mass one half. This only uses the support of the measure. -/
theorem exists_disk_of_half_mass (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h : μ upperHalfPlane = 1 / 2) :
    ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ Metric.closedBall z (r : ℝ) ⊆ upperHalfPlane ∧
      0 < μ (Metric.closedBall z (r : ℝ)) ∧ μ (Metric.closedBall z (r : ℝ)) < 1 := by
  have hpos : 0 < μ upperHalfPlane := by rw [h]; norm_num
  have hproper : μ upperHalfPlane < 1 := by rw [h]; norm_num
  obtain ⟨z, hzU, hzs⟩ := Measure.nonempty_inter_support_of_pos hpos
  have ho : IsOpen upperHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨t, ht, hB⟩ := Metric.isOpen_iff.mp ho z hzU
  let r : ℝ≥0 := ⟨t / 2, (half_pos ht).le⟩
  have hr : 0 < (r : ℝ) := half_pos ht
  have hsub : Metric.closedBall z (r : ℝ) ⊆ upperHalfPlane :=
    (Metric.closedBall_subset_ball (half_lt_self ht)).trans hB
  exact ⟨z, r, hr, hsub,
    (Measure.mem_support_iff_forall z).mp hzs _ (Metric.closedBall_mem_nhds z hr),
    (measure_mono hsub).trans_lt hproper⟩


/-- Center of the nth disk in an increasing exhaustion of the upper half-plane. -/
def exhaustionCenter (n : ℕ) : ℂ := ⟨0, (n : ℝ) + 2⟩

/-- With height h = n+2 the squared radius is h²−1. The lower boundary of
the disk consequently stays strictly above the real axis. -/
noncomputable def exhaustionRadius (n : ℕ) : ℝ≥0 :=
  ⟨Real.sqrt (((n : ℝ) + 2) ^ 2 - 1), Real.sqrt_nonneg _⟩

private theorem radius_sq (n : ℕ) :
    ((exhaustionRadius n : ℝ) ^ 2) = ((n : ℝ) + 2) ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem exhaustionRadius_pos (n : ℕ) : 0 < exhaustionRadius n := by
  change 0 < Real.sqrt _
  exact Real.sqrt_pos.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private theorem dist_center_sq (z : ℂ) (n : ℕ) :
    dist z (exhaustionCenter n) ^ 2 =
      ‖z‖ ^ 2 - 2 * ((n : ℝ) + 2) * z.im + ((n : ℝ) + 2) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, exhaustionCenter, sub_zero]
  ring

/-- The disk equation, after completing the square. -/
theorem mem_exhaustionClosedDisk (z : ℂ) (n : ℕ) :
    z ∈ Metric.closedBall (exhaustionCenter n) (exhaustionRadius n : ℝ) ↔
      ‖z‖ ^ 2 + 1 ≤ 2 * ((n : ℝ) + 2) * z.im := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (exhaustionRadius n).coe_nonneg,
    dist_center_sq, radius_sq]
  constructor <;> intro h <;> linarith

theorem mem_exhaustionOpenDisk (z : ℂ) (n : ℕ) :
    z ∈ Metric.ball (exhaustionCenter n) (exhaustionRadius n : ℝ) ↔
      ‖z‖ ^ 2 + 1 < 2 * ((n : ℝ) + 2) * z.im := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (exhaustionRadius n).coe_nonneg,
    dist_center_sq, radius_sq]
  constructor <;> intro h <;> linarith

theorem exhaustionClosedDisk_subset (n : ℕ) :
    Metric.closedBall (exhaustionCenter n) (exhaustionRadius n : ℝ) ⊆ upperHalfPlane := by
  intro z hz
  have hd := (mem_exhaustionClosedDisk z n).mp hz
  change 0 < z.im
  by_contra! h
  have ht := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * ((n : ℝ) + 2) by positivity) h
  linarith [sq_nonneg ‖z‖]

private theorem height_bound_mono {z : ℂ} {i j : ℕ} (hz : z ∈ upperHalfPlane) (hij : i ≤ j) :
    2 * ((i : ℝ) + 2) * z.im ≤ 2 * ((j : ℝ) + 2) * z.im := by
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right (by linarith) (show 0 < z.im from hz).le

theorem exhaustionClosedDisk_mono :
    Monotone (fun n => Metric.closedBall (exhaustionCenter n) (exhaustionRadius n : ℝ)) := by
  intro i j hij z hz
  exact (mem_exhaustionClosedDisk z j).mpr (((mem_exhaustionClosedDisk z i).mp hz).trans
    (height_bound_mono (exhaustionClosedDisk_subset i hz) hij))

private theorem exhaustionOpenDisk_mono :
    Monotone (fun n => Metric.ball (exhaustionCenter n) (exhaustionRadius n : ℝ)) := by
  intro i j hij z hz
  exact (mem_exhaustionOpenDisk z j).mpr (((mem_exhaustionOpenDisk z i).mp hz).trans_le
    (height_bound_mono (exhaustionClosedDisk_subset i (Metric.ball_subset_closedBall hz)) hij))

theorem iUnion_exhaustionOpenDisk :
    (⋃ n, Metric.ball (exhaustionCenter n) (exhaustionRadius n : ℝ)) = upperHalfPlane := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (fun n => Metric.ball_subset_closedBall.trans (exhaustionClosedDisk_subset n))
  · intro z hz
    change 0 < z.im at hz
    obtain ⟨n, hn⟩ := exists_nat_gt ((‖z‖ ^ 2 + 1) / (2 * z.im))
    have hn' := (div_lt_iff₀ (show 0 < 2 * z.im by positivity)).mp hn
    exact Set.mem_iUnion.mpr ⟨n, (mem_exhaustionOpenDisk z n).mpr (by nlinarith)⟩

theorem iUnion_exhaustionClosedDisk :
    (⋃ n, Metric.closedBall (exhaustionCenter n) (exhaustionRadius n : ℝ)) = upperHalfPlane := by
  apply Set.Subset.antisymm (Set.iUnion_subset exhaustionClosedDisk_subset)
  rw [← iUnion_exhaustionOpenDisk]
  exact Set.iUnion_mono (fun _ => Metric.ball_subset_closedBall)

/-- Every compact set contained in the open upper half-plane fits in the interior
of one disk in this same explicit increasing sequence. -/
theorem compact_subset_exhaustionOpenDisk {K : Set ℂ} (hc : IsCompact K)
    (hK : K ⊆ upperHalfPlane) :
    ∃ n, K ⊆ Metric.ball (exhaustionCenter n) (exhaustionRadius n : ℝ) := by
  apply hc.elim_directed_cover _ (fun _ => Metric.isOpen_ball)
  · rwa [iUnion_exhaustionOpenDisk]
  · exact exhaustionOpenDisk_mono.directed_le

/-- Continuity from below gives the Brown mass of the open region as the
supremum of the masses of these explicit closed disks. -/
theorem mass_upperHalfPlane_eq_iSup_disks (μ : Measure ℂ) :
    μ upperHalfPlane = ⨆ n, μ (Metric.closedBall (exhaustionCenter n) (exhaustionRadius n : ℝ)) := by
  rw [← iUnion_exhaustionClosedDisk]
  exact exhaustionClosedDisk_mono.directed_le.measure_iUnion

end HaagerupSchultz

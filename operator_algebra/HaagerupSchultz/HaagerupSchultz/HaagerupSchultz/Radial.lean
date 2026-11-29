import HaagerupSchultz.Projection
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences

/-!
# Translated radial growth spaces

Haagerup and Schultz use approximate vectors for powers of an operator in
Definition 3.1(i) and Lemma 3.2 of their 2009 paper. Here exponential growth
at most `r` is expressed by a big-O bound against every `s^n` with `s > r`.
For an open region, taking the closed span over its interior disks gives
a specific projection. Its ambient hyperinvariance and algebra membership
follow from estimates on operator powers. The Brown-measure trace identity
for this projection remains a separate input.
-/

open Filter Asymptotics MeasureTheory
open scoped Topology ENNReal NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The big-O condition for all larger radii is the nth-root limsup bound
used in Haagerup–Schultz, Definition 3.1(i). Extended nonnegative reals allow
an infinite limsup without a boundedness hypothesis. -/
theorem exponentialGrowth_iff_limsup {F : Type*} [SeminormedAddCommGroup F]
    (v : ℕ → F) (r : ℝ≥0) :
    (∀ s : ℝ, (r : ℝ) < s → v =O[atTop] (fun n : ℕ => s ^ n)) ↔
      limsup (fun n : ℕ => ENNReal.ofReal (‖v n‖ ^ (n : ℝ)⁻¹)) atTop ≤ r := by
  have hpow {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) :
      ‖v n‖ ^ (n : ℝ)⁻¹ ≤ s ↔ ‖v n‖ ≤ s ^ n := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_inv_le_iff_of_pos (norm_nonneg (v n)) hs (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  rw [Filter.limsup_le_iff']
  constructor
  · intro h y hy
    obtain ⟨t, hrt, hty⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    have hrt' : (r : ℝ) < (t : ℝ) := by exact_mod_cast hrt
    obtain ⟨s, hrs, hst⟩ := exists_between hrt'
    have ho := (h s hrs).trans_isLittleO
      (isLittleO_pow_pow_of_lt_left (r.coe_nonneg.trans hrs.le) hst)
    filter_upwards [ho.bound one_pos, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn' : ‖v n‖ ≤ (t : ℝ) ^ n := by
      simpa only [one_mul, Real.norm_of_nonneg (pow_nonneg t.coe_nonneg n)] using hn
    apply le_trans _ hty.le
    rw [ENNReal.ofReal_le_coe]
    exact (hpow t.coe_nonneg hn0).mpr hn'
  · intro h s hs
    let t : ℝ≥0 := ⟨s, r.coe_nonneg.trans hs.le⟩
    have hrt : (r : ℝ≥0∞) < t := by exact_mod_cast hs
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨1, ?_⟩
    filter_upwards [h t hrt, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    rw [ENNReal.ofReal_le_coe] at hn
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg (r.coe_nonneg.trans hs.le) n)]
    exact (hpow t.coe_nonneg hn0).mp hn

/-- A vector approximated by vectors whose images under the powers of `T`
have exponential growth rate at most `r`. The same approximating sequence
must work for every strictly larger rate. -/
def radialVectors (T : H →L[ℂ] H) (r : ℝ≥0) : Set H :=
  {x | ∃ u : ℕ → H, Tendsto u atTop (𝓝 x) ∧ ∀ s : ℝ, (r : ℝ) < s →
    (fun n : ℕ => (T ^ n) (u n)) =O[atTop] (fun n : ℕ => s ^ n)}

/-- Definition 3.1(i) written with the nth-root limsup of the norms. -/
theorem mem_radialVectors_iff {T : H →L[ℂ] H} {r : ℝ≥0} {x : H} :
    x ∈ radialVectors T r ↔ ∃ u : ℕ → H, Tendsto u atTop (𝓝 x) ∧
      limsup (fun n : ℕ => ENNReal.ofReal (‖(T ^ n) (u n)‖ ^ (n : ℝ)⁻¹)) atTop ≤ r := by
  simp only [radialVectors, Set.mem_ofPred_eq, exponentialGrowth_iff_limsup]

/-- The approximating-vector condition is linear. -/
def radialSubmodule (T : H →L[ℂ] H) (r : ℝ≥0) : Submodule ℂ H where
  carrier := radialVectors T r
  zero_mem' := by
    refine ⟨0, tendsto_const_nhds, fun s _ => ?_⟩
    simpa only [Pi.zero_apply, map_zero] using
      (isBigO_zero (E' := H) (fun n : ℕ => s ^ n) atTop)
  add_mem' := by
    rintro x y ⟨u, hu, hrate⟩ ⟨v, hv, hrate'⟩
    refine ⟨fun n => u n + v n, hu.add hv, fun s hs => ?_⟩
    simpa only [map_add] using (hrate s hs).add (hrate' s hs)
  smul_mem' := by
    rintro c x ⟨u, hu, hrate⟩
    refine ⟨fun n => c • u n, hu.const_smul c, fun s hs => ?_⟩
    simp only [map_smul]
    exact ((hrate s hs).const_smul_left c).congr_left (fun _ => rfl)

/-- Applying a commuting bounded operator preserves radial growth. -/
theorem mapsTo_radialVectors {A T : H →L[ℂ] H} (hA : Commute A T) (r : ℝ≥0) :
    Set.MapsTo A (radialVectors T r) (radialVectors T r) := by
  rintro x ⟨u, hu, hrate⟩
  refine ⟨fun n => A (u n), (A.continuous.tendsto x).comp hu, ?_⟩
  intro s hs
  have commuteAt (n : ℕ) : (T ^ n) (A (u n)) = A ((T ^ n) (u n)) :=
    congrArg (fun B : H →L[ℂ] H => B (u n)) (hA.pow_right n).eq.symm
  simp_rw [commuteAt]
  exact (A.isBigO_comp _ atTop).trans (hrate s hs)

/-- Select increasingly accurate rows of a triangular array, while retaining a
point in each column for all sufficiently large columns. -/
private theorem eventually_diagonal {p : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, p k n) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, p (j n) n := by
  classical
  choose N hN using (fun k => eventually_atTop.1 (h k))
  let j (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  refine ⟨j, tendsto_atTop.mpr (fun k => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (N k)] with n hnk hnN
    exact Nat.le_findGreatest hnk hnN
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (j n) n (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn)

/-- Simultaneous limits of vectors and their radial growth bounds stay within
the limiting radial space. This is the diagonal argument in Lemma 3.2. -/
theorem mem_radialVectors_of_tendsto {T : H →L[ℂ] H} {r : ℝ≥0}
    {a : ℕ → ℝ≥0} {y : ℕ → H} {x : H} (hy : ∀ k, y k ∈ radialVectors T (a k))
    (ha : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (r : ℝ))) (hyx : Tendsto y atTop (𝓝 x)) :
    x ∈ radialVectors T r := by
  choose u hu hroot using fun k => mem_radialVectors_iff.mp (hy k)
  obtain ⟨δ, _, hδpos, hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let rate (k : ℕ) : ℝ≥0 := ⟨a k + δ k, add_nonneg (a k).coe_nonneg (hδpos k).le⟩
  have happrox (k : ℕ) : ∀ᶠ n in atTop,
      dist (u k n) (y k) < δ k ∧
      ENNReal.ofReal (‖(T ^ n) (u k n)‖ ^ (n : ℝ)⁻¹) ≤ rate k := by
    have hlt : (a k : ℝ≥0∞) < rate k := by
      apply ENNReal.coe_lt_coe.mpr
      change (a k : ℝ) < (a k : ℝ) + δ k
      exact lt_add_of_pos_right _ (hδpos k)
    have hb := hroot k
    rw [Filter.limsup_le_iff'] at hb
    exact (Metric.tendsto_nhds.mp (hu k) _ (hδpos k)).and (hb (rate k) hlt)
  obtain ⟨j, hj, hd⟩ := eventually_diagonal happrox
  apply mem_radialVectors_iff.mpr
  refine ⟨fun n => u (j n) n, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    have hhalf := half_pos hε
    filter_upwards [hd, (hδ.comp hj).eventually_lt_const hhalf,
      Metric.tendsto_nhds.mp (hyx.comp hj) (ε / 2) hhalf] with n hn hδn hyn
    exact (dist_triangle _ (y (j n)) _).trans_lt
      ((add_lt_add (hn.1.trans hδn) hyn).trans_eq (add_halves ε))
  · rw [Filter.limsup_le_iff']
    intro b hb
    obtain ⟨c, hrc, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hlim : Tendsto (fun k => (a k : ℝ) + δ k) atTop (𝓝 (r : ℝ)) := by
      simpa only [add_zero] using ha.add hδ
    have hrc' : (r : ℝ) < c := by exact_mod_cast hrc
    filter_upwards [hd, (hlim.comp hj).eventually_lt_const hrc'] with n hn hrn
    apply hn.2.trans ((le_trans _ hcb.le) : (rate (j n) : ℝ≥0∞) ≤ b)
    apply ENNReal.coe_le_coe.mpr
    exact hrn.le

/-- Closedness of the inner radial space, Lemma 3.2(a). -/
theorem radialVectors_isClosed (T : H →L[ℂ] H) (r : ℝ≥0) :
    IsClosed (radialVectors T r) :=
  IsSeqClosed.isClosed fun _ _ hy hyx => mem_radialVectors_of_tendsto hy tendsto_const_nhds hyx

/-- The inner radial spaces are right-continuous in the radius, Lemma 3.2(b). -/
theorem radialVectors_eq_iInter (T : H →L[ℂ] H) (r : ℝ≥0) :
    radialVectors T r = ⋂ (s : ℝ≥0) (_ : r < s), radialVectors T s := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · rintro ⟨u, hu, h⟩ s hs
    exact ⟨u, hu, fun t ht => h t (lt_trans (show (r : ℝ) < s from hs) ht)⟩
  · intro hall
    obtain ⟨s, _, hs, hsr⟩ := exists_seq_strictAnti_tendsto r
    exact mem_radialVectors_of_tendsto (fun n => hall _ (hs n))
      ((NNReal.continuous_coe.tendsto r).comp hsr) tendsto_const_nhds

/-- All radial vectors from positive-radius closed disks contained in `U`. -/
def diskVectors (T : H →L[ℂ] H) (U : Set ℂ) : Set H :=
  {x | ∃ (z : ℂ) (r : ℝ≥0), 0 < r ∧ Metric.closedBall z (r : ℝ) ⊆ U ∧
    x ∈ radialVectors (T - algebraMap ℂ (H →L[ℂ] H) z) r}

/-- The closure gives a Hilbert subspace on which one can take the orthogonal
projection without a tracial or Brown-measure hypothesis. -/
def diskSubspace (T : H →L[ℂ] H) (U : Set ℂ) : Submodule ℂ H :=
  (Submodule.span ℂ (diskVectors T U)).topologicalClosure

theorem diskSubspace_isClosed (T : H →L[ℂ] H) (U : Set ℂ) :
    IsClosed (diskSubspace T U : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Closed linear spans of these translated growth spaces are hyperinvariant
under the entire ambient commutant. -/
theorem diskSubspace_hyperinvariant (T : H →L[ℂ] H) (U : Set ℂ) :
    Hyperinvariant T (diskSubspace T U) := by
  intro A hA
  have hgen : Set.MapsTo A (diskVectors T U) (diskVectors T U) := by
    rintro x ⟨z, r, hr, hU, hx⟩
    exact ⟨z, r, hr, hU, mapsTo_radialVectors
      (hA.sub_right (Algebra.commutes z A).symm) r hx⟩
  have hspan := Submodule.mapsTo_span (f := A.toLinearMap) hgen
  exact fun _ hx => hspan.closure A.continuous hx

theorem diskSubspace_mono (T : H →L[ℂ] H) {U V : Set ℂ} (huv : U ⊆ V) :
    diskSubspace T U ≤ diskSubspace T V := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro x ⟨z, r, hr, hU, hx⟩
  exact ⟨z, r, hr, hU.trans huv, hx⟩

/-- Every element of the commutant of `T` preserves the translated radial space. -/
theorem radialSubmodule_hyperinvariant (T : H →L[ℂ] H) (z : ℂ) (r : ℝ≥0) :
    Hyperinvariant T (radialSubmodule (T - algebraMap ℂ (H →L[ℂ] H) z) r) := by
  intro A hA x hx
  exact mapsTo_radialVectors (hA.sub_right (Algebra.commutes z A).symm) r hx

variable [CompleteSpace H]

noncomputable instance (T : H →L[ℂ] H) (U : Set ℂ) :
    (diskSubspace T U).HasOrthogonalProjection := by
  let : CompleteSpace (diskSubspace T U) :=
    (diskSubspace_isClosed T U).completeSpace_coe
  infer_instance

noncomputable instance (T : H →L[ℂ] H) (r : ℝ≥0) :
    (radialSubmodule T r).HasOrthogonalProjection := by
  let : CompleteSpace (radialSubmodule T r) := (radialVectors_isClosed T r).completeSpace_coe
  infer_instance

/-- The orthogonal projection onto the inner radial space of `T - z I`.
It is constructed from powers, limits and the Hilbert space inner product. -/
noncomputable def radialProjection {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (hT : T ∈ M) (z : ℂ) (r : ℝ≥0) : M :=
  ⟨(radialSubmodule (T - algebraMap ℂ (H →L[ℂ] H) z) r).starProjection,
    projection_mem_of_hyperinvariant hT isStarProjection_starProjection (by
      rw [Submodule.range_starProjection]
      exact radialSubmodule_hyperinvariant T z r)⟩

/-- For a single closed disk the remaining analytic input is exactly its radial
projection's trace, as in Haagerup–Schultz Lemmas 7.16(iii) and 7.18, applied to a translate.
This suffices to produce the cut without a general Borel projection theorem. -/
theorem spectralCut_of_radialProjection_trace {M : VonNeumannAlgebra H}
    {T : H →L[ℂ] H} (hT : T ∈ M) {z : ℂ} {r : ℝ≥0} {μ : Measure ℂ} {τ : M → ℝ≥0∞}
    (htrace : τ (radialProjection hT z r) = μ (Metric.closedBall z (r : ℝ))) :
    HasSpectralCut M T μ τ (Metric.closedBall z (r : ℝ)) := by
  refine ⟨radialProjection hT z r, isStarProjection_starProjection, ?_, htrace⟩
  change Hyperinvariant T (radialSubmodule _ r).starProjection.range
  rw [Submodule.range_starProjection]
  exact radialSubmodule_hyperinvariant T z r

/-- A specific candidate projection for an open cut in a concrete von Neumann algebra. -/
noncomputable def diskProjection {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (hT : T ∈ M) (U : Set ℂ) : M :=
  ⟨(diskSubspace T U).starProjection, projection_mem_of_hyperinvariant hT
    isStarProjection_starProjection (by
      rw [Submodule.range_starProjection]
      exact diskSubspace_hyperinvariant T U)⟩

/-- For the disk-span candidate it suffices to prove the trace formula.
A separate existence hypothesis for a hyperinvariant projection is unnecessary. -/
theorem spectralCut_of_diskProjection_trace {M : VonNeumannAlgebra H}
    {T : H →L[ℂ] H} (hT : T ∈ M) {U : Set ℂ} {μ : Measure ℂ} {τ : M → ℝ≥0∞}
    (htrace : τ (diskProjection hT U) = μ U) : HasSpectralCut M T μ τ U := by
  refine ⟨diskProjection hT U, isStarProjection_starProjection, ?_, htrace⟩
  change Hyperinvariant T (diskSubspace T U).starProjection.range
  rw [Submodule.range_starProjection]
  exact diskSubspace_hyperinvariant T U

end HaagerupSchultz

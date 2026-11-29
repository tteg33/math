import BishopOperators.HalfPlaneExhaustion

/-! Testing upper radial nesting in quotient representations. A bounded
intertwiner carries the actual approximating sequences to approximating
sequences. In particular the quotient by an invariant radial subspace can
test inclusion of any smaller translated radial space. -/

noncomputable section

open MeasureTheory Filter Set HaagerupSchultz OAI.Invariant233 Asymptotics
open scoped Topology NNReal ENNReal HaagerupSchultz

namespace BishopOperators

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A bounded intertwiner carries radial vectors to radial vectors, including
when the domain and target Hilbert spaces differ. -/
theorem mapsTo_radialVectors_of_intertwiner (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (q : H →L[ℂ] G) (h : ∀ v, q (A v) = B (q v)) (r : ℝ≥0) :
    MapsTo q (radialVectors A r) (radialVectors B r) := by
  have hp (n : ℕ) (v : H) : (B ^ n) (q v) = q ((A ^ n) v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change B ((B ^ n) (q v)) = q (A ((A ^ n) v))
      rw [ih, h]
  rintro x ⟨u, hu, hrate⟩
  refine ⟨fun n => q (u n), (q.continuous.tendsto x).comp hu, fun s hs => ?_⟩
  simp_rw [hp]
  exact (q.isBigO_comp _ atTop).trans (hrate s hs)

/-- Compression to K-perp, representing the Hilbert quotient by K. -/
def quotientCompression (T : H →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    Kᗮ →L[ℂ] Kᗮ := Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL

theorem quotientCompression_intertwines {T : H →L[ℂ] H} (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (h : ∀ v ∈ K, T v ∈ K) (x : H) :
    Kᗮ.orthogonalProjectionOnto (T x) = quotientCompression T K (Kᗮ.orthogonalProjectionOnto x) := by
  have hx : x - (Kᗮ.orthogonalProjectionOnto x : H) ∈ K := by
    rw [K.orthogonalProjectionOnto_orthogonal]
    simpa only [sub_sub_cancel] using K.starProjection_apply_mem x
  have hq : Kᗮ.orthogonalProjectionOnto (T (x - (Kᗮ.orthogonalProjectionOnto x : H))) = 0 := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    rw [Submodule.orthogonal_orthogonal]
    exact h _ hx
  rw [map_sub, map_sub, sub_eq_zero] at hq
  exact hq

/-- If the quotient has no radial vectors in a translated disk then the
original radial space is contained in the invariant subspace. -/
theorem radial_le_of_quotient_zero {T : H →L[ℂ] H} (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (h : ∀ v ∈ K, T v ∈ K) (z : ℂ) (r : ℝ≥0)
    (hz : radialSubmodule (quotientCompression T K - algebraMap ℂ _ z) r = ⊥) :
    radialSubmodule (T - algebraMap ℂ _ z) r ≤ K := by
  intro v hv
  let q := Kᗮ.orthogonalProjectionOnto
  have hi (w : H) : q ((T - algebraMap ℂ _ z) w) = (quotientCompression T K - algebraMap ℂ _ z) (q w) := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
    rw [quotientCompression_intertwines K h]
  have hq : q v ∈ radialSubmodule (quotientCompression T K - algebraMap ℂ _ z) r :=
    mapsTo_radialVectors_of_intertwiner _ _ q hi r hv
  rw [hz] at hq
  have hm := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (show q v = 0 from hq)
  simpa only [Submodule.orthogonal_orthogonal] using hm

variable [CompleteSpace H]

/-- For the canonical half-plane span, a sufficient analytic hypothesis is
the vanishing of inner disk spaces of the complementary compressions. -/
theorem upperRadialNesting_of_quotient_zero (T : H →L[ℂ] H)
    (hz : ∀ (z : ℂ) (r : ℝ≥0) (n : ℕ), 0 < r →
      Metric.closedBall z (r : ℝ) ⊆ Metric.ball (exhaustionCenter n) (exhaustionRadius n : ℝ) →
      let K := radialSubmodule (T - algebraMap ℂ _ (exhaustionCenter n)) (exhaustionRadius n)
      radialSubmodule (quotientCompression T K - algebraMap ℂ _ z) r = ⊥) :
    HasUpperRadialNesting T := by
  intro z r n hr hD
  apply radial_le_of_quotient_zero _ _ z r (hz z r n hr hD)
  exact radialSubmodule_hyperinvariant T _ _ T (Commute.refl T)

end BishopOperators

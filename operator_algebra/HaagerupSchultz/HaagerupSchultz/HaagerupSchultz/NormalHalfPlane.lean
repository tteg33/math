import HaagerupSchultz.NormalRadialBound

/-! For a normal constant-modulus operator the disk of radius √(4+R²)
about 2i cuts its spectral circle at the real axis. Its complementary
radial subspace has numerical range in the closed lower half-plane. -/

noncomputable section
open Filter Set
open scoped Topology NNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Radius of the disk centered at 2i whose boundary crosses the real axis at ±R. -/
def normalHalfRadius (R : ℝ) : ℝ≥0 := ⟨Real.sqrt (4+R^2), Real.sqrt_nonneg _⟩

/-- The geometric definition uses the ordinary translated radial subspace. -/
def normalHalfSpace (N : H →L[ℂ] H) (R : ℝ) : Submodule ℂ H :=
  radialSubmodule (N - algebraMap ℂ _ (2*Complex.I)) (normalHalfRadius R)

noncomputable instance (N : H →L[ℂ] H) (R : ℝ) : (normalHalfSpace N R).HasOrthogonalProjection := by
  unfold normalHalfSpace
  infer_instance

private theorem commute_shift {N : H →L[ℂ] H} (hn : Commute (star N) N) (z : ℂ) :
    Commute (star (N - algebraMap ℂ _ z)) (N - algebraMap ℂ _ z) := by
  rw [star_sub, ← algebraMap_star_comm]
  exact (hn.sub_right (Algebra.commute_algebraMap_right _ _)).sub_left (Algebra.commute_algebraMap_left _ _)

/-- On the orthogonal complement of the normal upper spectral half, the imaginary part
of every numerical-range coefficient is nonpositive. -/
theorem im_inner_le_zero_of_mem_normalHalfSpace_orthogonal {N : H →L[ℂ] H}
    (hn : Commute (star N) N) (R : ℝ) (hR : ∀ x, ‖N x‖ = R*‖x‖)
    {x : H} (hx : x ∈ (normalHalfSpace N R)ᗮ) : (inner ℂ x (N x)).im ≤ 0 := by
  let S := N - algebraMap ℂ (H →L[ℂ] H) (2*Complex.I)
  have h := radial_orthogonal_norm_le (S := S) (commute_shift hn _) (normalHalfRadius R) hx
  have hs := pow_le_pow_left₀ (mul_nonneg (normalHalfRadius R).2 (norm_nonneg x)) h 2
  change (Real.sqrt (4+R^2)*‖x‖)^2 ≤ ‖N x - (2*Complex.I) • x‖^2 at hs
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_rev, norm_sub_sq (𝕜 := ℂ),
    norm_smul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one, hR, inner_smul_left] at hs
  change _ ≤ (2*‖x‖)^2 - 2 * (starRingEnd ℂ (2*Complex.I) * inner ℂ x (N x)).re + (R*‖x‖)^2 at hs
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at hs
  norm_num at hs
  nlinarith only [hs]

/-- An upper-half-plane scalar is separated in norm from the lower radial summand
by at least its imaginary part. -/
theorem normal_lower_translate_bound {N : H →L[ℂ] H} (hn : Commute (star N) N)
    (R : ℝ) (hR : ∀ x, ‖N x‖ = R*‖x‖) (a : ℂ)
    {x : H} (hx : x ∈ (normalHalfSpace N R)ᗮ) :
    a.im * ‖x‖ ≤ ‖(N - algebraMap ℂ _ a) x‖ := by
  by_cases hzero : x = 0
  · simp [hzero]
  have hp := norm_pos_iff.mpr hzero
  have hn' := im_inner_le_zero_of_mem_normalHalfSpace_orthogonal hn R hR hx
  have h : (inner ℂ x (a • x - N x)).im ≤ ‖x‖ * ‖a • x - N x‖ :=
    (Complex.im_le_norm _).trans (norm_inner_le_norm _ _)
  have hsx : inner ℂ x x = ((‖x‖^2 : ℝ) : ℂ) := by
    calc
      _ = (‖x‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
      _ = _ := (Complex.ofReal_pow _ _).symm
  rw [inner_sub_right, inner_smul_right, hsx, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re] at h
  change a.im * ‖x‖ ≤ ‖N x - a • x‖
  rw [norm_sub_rev]
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [h, hn']

/-- Each upper translate preserves the lower radial summand. -/
theorem maps_normalHalfSpace_orthogonal {N : H →L[ℂ] H} (hn : Commute (star N) N)
    (R : ℝ) (a : ℂ) {x : H} (hx : x ∈ (normalHalfSpace N R)ᗮ) :
    (N - algebraMap ℂ _ a) x ∈ (normalHalfSpace N R)ᗮ := by
  let K := normalHalfSpace N R
  have hstar (v : H) (hv : v ∈ K) : star N v ∈ K :=
    mapsTo_radialVectors (hn.sub_right (Algebra.commute_algebraMap_right _ _)) _ hv
  apply K.orthogonal.sub_mem _ (K.orthogonal.smul_mem a hx)
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  exact (N.adjoint_inner_left x v).symm.trans (Submodule.inner_right_of_mem_orthogonal (hstar v hv) hx)

/-- Padding the lower compression by a scalar on the upper summand gives a
bounded-below operator on the whole Hilbert space. -/
theorem normal_lower_padded_expansive {N : H →L[ℂ] H} (hn : Commute (star N) N)
    (R : ℝ) (hR : ∀ x, ‖N x‖ = R*‖x‖) (a c : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (ha : d ≤ a.im) (hc : d ≤ ‖c‖) (x : H) :
    let p := (normalHalfSpace N R).starProjection
    let q := 1-p
    d * ‖x‖ ≤ ‖(q * (N-algebraMap ℂ _ a) * q + c • p) x‖ := by
  let K := normalHalfSpace N R
  let p := K.starProjection
  let y := p x
  let w := x - y
  let A := N-algebraMap ℂ (H →L[ℂ] H) a
  have hy : y ∈ K := K.starProjection_apply_mem _
  have hw : w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hAw : A w ∈ Kᗮ := maps_normalHalfSpace_orthogonal hn R a hw
  have hp : p (A w) = 0 := K.starProjection_apply_eq_zero_iff.mpr hAw
  have hsum : w + y = x := sub_add_cancel _ _
  have hxy : ‖x‖^2 = ‖w‖^2 + ‖y‖^2 := by
    calc
      ‖x‖^2 = ‖w+y‖^2 := congrArg (fun v : H => ‖v‖^2) hsum.symm
      _ = _ := by simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w y
          (Submodule.inner_left_of_mem_orthogonal hy hw))
  have hval : ‖A w + c • y‖^2 = ‖A w‖^2 + ‖c • y‖^2 := by
    simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A w) (c • y)
      (Submodule.inner_left_of_mem_orthogonal (K.smul_mem c hy) hAw))
  change d * ‖x‖ ≤ ‖A w - p (A w) + c • y‖
  rw [hp, sub_zero]
  have h₁ := (mul_le_mul_of_nonneg_right ha (norm_nonneg w)).trans (normal_lower_translate_bound hn R hR a hw)
  have h₂ : d * ‖y‖ ≤ ‖c • y‖ := (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (norm_smul _ _).symm
  apply (sq_le_sq₀ (mul_nonneg hd (norm_nonneg x)) (norm_nonneg _)).mp
  have h₃ := add_le_add (pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg _)) h₁ 2)
    (pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg _)) h₂ 2)
  simpa only [mul_pow, hval, hxy, mul_add] using h₃

end HaagerupSchultz

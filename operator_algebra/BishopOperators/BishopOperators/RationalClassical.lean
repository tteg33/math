import BishopOperators.Classical
import BishopOperators.Rational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Rational angles for the actual bounded Bishop operator on complex circle L². -/

noncomputable section

namespace BishopOperators

open Set MeasureTheory Filter
open scoped BigOperators ComplexConjugate

/-- The real-valued multiplier on the circle before the residual translation. -/
def circleProduct (α : UnitAddCircle) (n : ℕ) (x : UnitAddCircle) : ℝ :=
  ∏ k ∈ Finset.range n, (AddCircle.equivIco 1 0 (x + k • α)).val

theorem circleProduct_mk (α t : ℝ) (n : ℕ) :
    circleProduct (α : UnitAddCircle) n (t : UnitAddCircle) = Rational.orbitProduct α n t := by
  apply Finset.prod_congr rfl
  intro k _
  change ((AddCircle.equivIco 1 0 ((t : UnitAddCircle) + k • (α : UnitAddCircle))).val) = _
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add]
  simpa [nsmul_eq_mul] using (AddCircle.coe_equivIco_mk_apply 1 (t + k • α))

theorem bishop_power_apply_ae (α : UnitAddCircle) (n : ℕ) (f : ClassicalSpace) :
    (bishop α ^ n) f =ᵐ[volume] fun x ↦
      (circleProduct α n x : ℂ) * f (x + n • α) := by
  induction n generalizing f with
  | zero =>
    simp [circleProduct]
  | succ n ih =>
    have hshift := (measurePreserving_add_right (volume : Measure UnitAddCircle) (n • α)).quasiMeasurePreserving
      |>.ae (bishop_apply_ae α f)
    filter_upwards [ih (bishop α f), hshift] with x h₁ h₂
    rw [pow_succ]
    change ((bishop α ^ n) ((bishop α) f)) x = _
    rw [h₁]
    change (bishop α f) (x + n • α) = weight (x + n • α) * f ((x + n • α) + α) at h₂
    rw [h₂]
    simp only [circleProduct, Finset.prod_range_succ, Complex.ofReal_mul, succ_nsmul,
      add_assoc, mul_assoc, weight]

private theorem rational_period (p : ℤ) {q : ℕ} (hq : 0 < q) :
    q • (((p : ℝ) / q : ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show (q : ℝ) * ((p : ℝ) / q) = p by
    field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨p, by simp⟩

theorem rational_bishop_power_apply_ae (p : ℤ) {q : ℕ} (hq : 0 < q) (f : ClassicalSpace) :
    let α : UnitAddCircle := ((p : ℝ) / q : ℝ)
    (bishop α ^ q) f =ᵐ[volume] fun x ↦ (circleProduct α q x : ℂ) * f x := by
  simpa only [rational_period p hq, add_zero] using
    bishop_power_apply_ae (((p : ℝ) / q : ℝ) : UnitAddCircle) q f

theorem rational_bishop_power_selfAdjoint (p : ℤ) {q : ℕ} (hq : 0 < q) :
    IsSelfAdjoint (bishop (((p : ℝ) / q : ℝ) : UnitAddCircle) ^ q) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rational_bishop_power_apply_ae p hq f,
    rational_bishop_power_apply_ae p hq g] with x hx hy
  change inner ℂ (((bishop _ ^ q) f) x) (g x) = inner ℂ (f x) (((bishop _ ^ q) g) x)
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_assoc, mul_left_comm]

theorem rational_bishop_power_not_scalar (p : ℤ) {q : ℕ} (hq : 0 < q) (r : ℝ) :
    bishop (((p : ℝ) / q : ℝ) : UnitAddCircle) ^ q ≠
      algebraMap ℝ (ClassicalSpace →L[ℂ] ClassicalSpace) r := by
  let α : UnitAddCircle := ((p : ℝ) / q : ℝ)
  let v : ClassicalSpace := Lp.const 2 volume (1 : ℂ)
  intro he
  have hact : (bishop α ^ q) v = r • v := by rw [show bishop α ^ q = _ from he]; rfl
  have hc : ∀ᵐ x : UnitAddCircle, circleProduct α q x = r := by
    have hpow := rational_bishop_power_apply_ae p hq v
    change (bishop α ^ q) v =ᵐ[volume] _ at hpow
    rw [hact] at hpow
    filter_upwards [hpow, Lp.coeFn_smul r v, Lp.coeFn_const 2 volume (1 : ℂ)] with x hp hs hv
    change v x = 1 at hv
    change (r • v) x = r • v x at hs
    change (r • v) x = (circleProduct α q x : ℂ) * v x at hp
    rw [hs, hv] at hp
    simpa [Algebra.smul_def] using congrArg Complex.re hp.symm
  have hreal : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      Rational.orbitProduct ((p : ℝ) / q) q t = r := by
    have h := (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae hc
    simpa only [zero_add, α, circleProduct_mk] using h
  rw [← restrict_Ico_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ico] at hreal
  obtain ⟨c, hsmall, hlarge⟩ := Rational.orbitProduct_positive_cut p hq
  rcases le_total c r with h | h
  · apply hsmall.ne'
    apply nonpos_iff_eq_zero.mp (le_trans (measure_mono ?_) (ae_iff.mp hreal).le)
    intro t ht heq
    exact (not_lt_of_ge h) ((heq ht.1) ▸ ht.2)
  · apply hlarge.ne'
    apply nonpos_iff_eq_zero.mp (le_trans (measure_mono ?_) (ae_iff.mp hreal).le)
    intro t ht heq
    exact (not_lt_of_ge h) ((heq ht.1) ▸ ht.2)

/-- For every rational parameter the classical circle L² operator admits a nonzero,
proper, closed hyperinvariant subspace that reduces it. -/
theorem rational_bishop_reducing_hyperinvariant (p : ℤ) {q : ℕ} (hq : 0 < q) :
    let T := bishop (((p : ℝ) / q : ℝ) : UnitAddCircle)
    ∃ K : Submodule ℂ ClassicalSpace, K ≠ ⊥ ∧ K ≠ ⊤ ∧ IsClosed (K : Set ClassicalSpace) ∧
      (∀ (A : ClassicalSpace →L[ℂ] ClassicalSpace), Commute A T → ∀ v ∈ K, A v ∈ K) ∧
      (∀ v ∈ K, (star T) v ∈ K) :=
  by
    rcases subsingleton_or_nontrivial ClassicalSpace with hs | hn
    · exact False.elim (rational_bishop_power_not_scalar p hq 0
        (ContinuousLinearMap.ext fun _ ↦ hs.elim _ _))
    · exact Rational.closed_hyperinvariant_of_selfAdjoint_power _ q
        (rational_bishop_power_selfAdjoint p hq) (rational_bishop_power_not_scalar p hq)

private theorem circleProduct_countable_level (α : ℝ) {n : ℕ} (hn : 0 < n) (r : ℝ) :
    {x : UnitAddCircle | circleProduct (α : UnitAddCircle) n x = r}.Countable := by
  apply ((Rational.orbitProduct_countable_level α r hn).image (fun y : ℝ ↦ (y : UnitAddCircle))).mono
  intro x hx
  let y := (AddCircle.equivIco 1 0 x).val
  have hy : (y : UnitAddCircle) = x := AddCircle.coe_equivIco
  refine ⟨y, ?_, hy⟩
  change Rational.orbitProduct α n y = r
  rw [← circleProduct_mk, hy]
  exact hx

/-- Every eigenspace of the rational power is zero. Its real multiplier has countable
level sets, and Haar volume on the circle vanishes on singletons. -/
theorem rational_bishop_power_eigenvector_eq_zero (p : ℤ) {q : ℕ} (hq : 0 < q)
    (z : ℂ) (f : ClassicalSpace)
    (he : (bishop (((p : ℝ) / q : ℝ) : UnitAddCircle) ^ q) f = z • f) : f = 0 := by
  let α : UnitAddCircle := ((p : ℝ) / q : ℝ)
  have : NullSingletonClass (volume : Measure UnitAddCircle) :=
    ⟨fun x ↦ by simpa using (AddCircle.volume_closedBall 1 (x := x) 0)⟩
  have hne : ∀ᵐ x : UnitAddCircle, circleProduct α q x ≠ z.re := by
    exact ae_iff.mpr (by simpa only [not_not] using
      (circleProduct_countable_level ((p : ℝ) / q) hq z.re).measure_zero volume)
  have hpow := rational_bishop_power_apply_ae p hq f
  change (bishop α ^ q) f =ᵐ[volume] _ at hpow
  rw [he] at hpow
  apply Lp.ext
  filter_upwards [hpow, hne, Lp.coeFn_smul z f, Lp.coeFn_zero (p := 2) (μ := (volume : Measure UnitAddCircle)) (E := ℂ)] with x h hn hs hzero
  change (z • f) x = (circleProduct α q x : ℂ) * f x at h
  change (z • f) x = z * (f x) at hs
  rw [hs] at h
  have hnot : z ≠ (circleProduct α q x : ℂ) := fun h' ↦ hn (congrArg Complex.re h'.symm)
  have hf : f x = 0 := Classical.byContradiction fun hp ↦ hnot (mul_right_cancel₀ hp h)
  exact hf.trans hzero.symm

private theorem infinite_of_invariant (S : ClassicalSpace →L[ℂ] ClassicalSpace)
    (he : ∀ z : ℂ, ∀ v, S v = z • v → v = 0) (K : Submodule ℂ ClassicalSpace)
    (hK : K ≠ ⊥) (hinv : ∀ v ∈ K, S v ∈ K) : ¬ FiniteDimensional ℂ K := by
  intro hfin
  have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hK
  let R := S.toLinearMap.restrict (p := K) (q := K) (fun v hv ↦ hinv v hv)
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue R
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have heq : S v = z • (v : ClassicalSpace) := congrArg Subtype.val hv.apply_eq_smul
  exact hv.2 (Subtype.ext (he z v heq))

/-- For every rational angle, the concrete L² Bishop operator has a reducing
hyperinvariant half-space: both the subspace and its orthogonal complement are
infinite dimensional. This includes integer angles (`q = 1`). -/
theorem rational_bishop_reducing_hyperinvariant_halfSpace (p : ℤ) {q : ℕ} (hq : 0 < q) :
    let T := bishop (((p : ℝ) / q : ℝ) : UnitAddCircle)
    ∃ K : Submodule ℂ ClassicalSpace, IsClosed (K : Set ClassicalSpace) ∧
      (¬ FiniteDimensional ℂ K) ∧ (¬ FiniteDimensional ℂ Kᗮ) ∧
      (∀ (A : ClassicalSpace →L[ℂ] ClassicalSpace), Commute A T → ∀ v ∈ K, A v ∈ K) ∧
      (∀ v ∈ K, (star T) v ∈ K) := by
  let T := bishop (((p : ℝ) / q : ℝ) : UnitAddCircle)
  obtain ⟨K, hbot, htop, hclosed, hhyper, hadj⟩ := rational_bishop_reducing_hyperinvariant p hq
  have : CompleteSpace K := hclosed.completeSpace_coe
  have hpow : ∀ v ∈ K, (T ^ q) v ∈ K := hhyper _ ((Commute.refl T).pow_left q)
  have hsym := (rational_bishop_power_selfAdjoint p hq).isSymmetric
  have horth : ∀ v ∈ Kᗮ, (T ^ q) v ∈ Kᗮ := by
    intro v hv u hu
    change inner ℂ u ((T ^ q) v) = 0
    exact (hsym u v).symm.trans (hv _ (hpow u hu))
  have he := rational_bishop_power_eigenvector_eq_zero p hq
  exact ⟨K, hclosed, infinite_of_invariant (T ^ q) he K hbot hpow,
    infinite_of_invariant (T ^ q) he Kᗮ (fun h ↦ htop (Submodule.orthogonal_eq_bot_iff.mp h)) horth,
    hhyper, hadj⟩

end BishopOperators

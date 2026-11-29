import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational rotations

The circle is represented by one-periodic functions on the real line. On representatives,
the Bishop operator has a finite-product power formula. At a rational angle the rotation
disappears after a full period. Its multiplier separates two sets of positive Lebesgue measure.
A separate Hilbert-space lemma gives a closed hyperinvariant subspace when a selfadjoint
power is non-scalar.
-/

open Set MeasureTheory
open scoped BigOperators

namespace BishopOperators.Rational

/-- The lift of the classical Bishop operator to functions on the real line. -/
noncomputable def bishopLift (α : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Int.fract t • f (t + α)

/-- The real multiplier in the formula for the `n`th power. -/
noncomputable def orbitProduct (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, Int.fract (t + (k : ℝ) * α)

theorem bishopLift_iterate (α : ℝ) (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    (bishopLift α)^[n] f t = orbitProduct α n t • f (t + (n : ℝ) * α) := by
  induction n generalizing f with
  | zero => simp [orbitProduct]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [bishopLift, orbitProduct, Finset.prod_range_succ, Nat.cast_succ, smul_smul]
    rw [show t + (n : ℝ) * α + α = t + ((n : ℝ) + 1) * α by ring]

/-- A rational period gives a multiplication operator on periodic representatives.
The numerator may be negative, and the fraction need not be reduced. -/
theorem bishopLift_rational_power (p : ℤ) {q : ℕ} (hq : 0 < q)
    {f : ℝ → ℂ} (hf : Function.Periodic f 1) (t : ℝ) :
    (bishopLift ((p : ℝ) / q))^[q] f t = orbitProduct ((p : ℝ) / q) q t • f t := by
  rw [bishopLift_iterate, show (q : ℝ) * ((p : ℝ) / q) = p by
    field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']]
  rw [show f (t + (p : ℝ)) = f t by simpa using hf.int_mul p t]

private theorem fract_rational_cell (p : ℤ) (k : ℕ) {q : ℕ} (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Ico 0 (1 / (q : ℝ))) :
    Int.fract (t + (k : ℝ) * ((p : ℝ) / q)) =
      t + (((k : ℤ) * p % (q : ℤ) : ℤ) : ℝ) / q := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqi : 0 < (q : ℤ) := by exact_mod_cast hq
  have hr : 0 ≤ (k : ℤ) * p % (q : ℤ) := Int.emod_nonneg _ hqi.ne'
  have hs : (k : ℤ) * p % (q : ℤ) + 1 ≤ (q : ℤ) :=
    Int.add_one_le_iff.mpr (Int.emod_lt_of_pos _ hqi)
  have hsr : (((k : ℤ) * p % (q : ℤ) : ℤ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hs
  have hk : (k : ℝ) * ((p : ℝ) / q) = (((k : ℤ) * p : ℤ) : ℝ) / q := by
    push_cast
    ring
  rw [hk, ← Int.fract_add_fract t, Int.fract_div_intCast_eq_div_intCast_mod]
  apply Int.fract_eq_self.mpr
  constructor
  · exact add_nonneg ht.1 (div_nonneg (by exact_mod_cast hr) hqr.le)
  · calc
      _ < 1 / (q : ℝ) + (((k : ℤ) * p % (q : ℤ) : ℤ) : ℝ) / q := add_lt_add_left ht.2 _
      _ ≤ 1 := by rw [← add_div, div_le_one hqr]; linarith

theorem orbitProduct_strictMonoOn (p : ℤ) {q : ℕ} (hq : 0 < q) :
    StrictMonoOn (orbitProduct ((p : ℝ) / q) q) (Ioo 0 (1 / (q : ℝ))) := by
  intro x hx y hy hxy
  unfold orbitProduct
  apply Finset.prod_lt_prod_of_nonempty₀
  · intro k _
    rw [fract_rational_cell p k hq ⟨hx.1.le, hx.2⟩]
    exact add_pos_of_pos_of_nonneg hx.1 (div_nonneg (by
      exact_mod_cast Int.emod_nonneg ((k : ℤ) * p) (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne'))
      (Nat.cast_nonneg _))
  · intro k _
    rw [fract_rational_cell p k hq ⟨hx.1.le, hx.2⟩, fract_rational_cell p k hq ⟨hy.1.le, hy.2⟩]
    exact add_lt_add_left hxy _
  · exact ⟨0, Finset.mem_range.mpr hq⟩

/-- Both sides of a single spectral cut have positive Lebesgue measure inside `[0,1)`. -/
theorem orbitProduct_positive_cut (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ c : ℝ,
      0 < volume {t : ℝ | t ∈ Ico 0 1 ∧ orbitProduct ((p : ℝ) / q) q t < c} ∧
      0 < volume {t : ℝ | t ∈ Ico 0 1 ∧ c < orbitProduct ((p : ℝ) / q) q t} := by
  let d := 1 / (q : ℝ)
  have hd : 0 < d := one_div_pos.mpr (by exact_mod_cast hq)
  have hd1 : d ≤ 1 := (div_le_one (by exact_mod_cast hq : 0 < (q : ℝ))).mpr
    (by exact_mod_cast hq)
  have hm : d / 2 ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
  have hs := orbitProduct_strictMonoOn p hq
  refine ⟨orbitProduct ((p : ℝ) / q) q (d / 2), ?_, ?_⟩
  · have hpos : 0 < volume (Ioo 0 (d / 2)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    apply hpos.trans_le (measure_mono ?_)
    intro x hx
    have hx' : x ∈ Ioo 0 d := ⟨hx.1, hx.2.trans hm.2⟩
    exact ⟨⟨hx.1.le, hx'.2.trans_le hd1⟩, hs hx' hm hx.2⟩
  · have hpos : 0 < volume (Ioo (d / 2) d) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    apply hpos.trans_le (measure_mono ?_)
    intro x hx
    have hx' : x ∈ Ioo 0 d := ⟨hm.1.trans hx.1, hx.2⟩
    exact ⟨⟨hx'.1.le, hx.2.trans_le hd1⟩, hs hm hx' hx.1⟩

/-- Every level of a nonempty orbit product is countable. Within a fixed pattern
of integer parts, all fractional factors increase with the initial coordinate. -/
theorem orbitProduct_countable_level (α r : ℝ) {n : ℕ} (hn : 0 < n) :
    {t : ℝ | orbitProduct α n t = r}.Countable := by
  let pat := fun t : ℝ ↦ fun k : Fin n ↦ ⌊t + (k : ℝ) * α⌋
  have inc {s t : ℝ} (hlt : s < t) (hp : pat s = pat t) :
      orbitProduct α n s < orbitProduct α n t := by
    have hinc (k : ℕ) (hk : k ∈ Finset.range n) :
        Int.fract (s + (k : ℝ) * α) < Int.fract (t + (k : ℝ) * α) := by
      have hfl := congrFun hp ⟨k, Finset.mem_range.mp hk⟩
      change ⌊s + (k : ℝ) * α⌋ = ⌊t + (k : ℝ) * α⌋ at hfl
      simp only [Int.fract, hfl]
      linarith
    unfold orbitProduct
    by_cases hpos : ∀ k ∈ Finset.range n, 0 < Int.fract (s + (k : ℝ) * α)
    · exact Finset.prod_lt_prod_of_nonempty₀ hpos hinc ⟨0, Finset.mem_range.mpr hn⟩
    · push Not at hpos
      obtain ⟨k, hk, hz⟩ := hpos
      rw [Finset.prod_eq_zero hk (le_antisymm hz (Int.fract_nonneg _))]
      exact Finset.prod_pos fun j hj ↦ (Int.fract_nonneg _).trans_lt (hinc j hj)
  apply Set.MapsTo.countable_of_injOn (t := Set.univ) (f := pat) (fun _ _ ↦ Set.mem_univ _)
    _ Set.countable_univ
  intro s hs t ht heq
  change orbitProduct α n s = r at hs
  change orbitProduct α n t = r at ht
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim ((inc h heq).ne (hs.trans ht.symm))
  · exact h
  · exact False.elim ((inc h heq.symm).ne (ht.trans hs.symm))

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cfc_ne_zero_of_mem {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : x ∈ spectrum ℝ S)
    (hne : f x ≠ 0) : cfc f S ≠ 0 := by
  intro h
  rw [← cfc_const_zero ℝ S] at h
  exact hne (eqOn_of_cfc_eq_cfc h hf.continuousOn continuousOn_const hS hx)

/-- A bounded operator with a non-scalar selfadjoint power has a nonzero proper closed
hyperinvariant subspace, stable also under the adjoint of the operator. -/
theorem closed_hyperinvariant_of_selfAdjoint_power [Nontrivial H] (T : H →L[ℂ] H) (q : ℕ)
    (hS : IsSelfAdjoint (T ^ q))
    (hn : ∀ r : ℝ, T ^ q ≠ algebraMap ℝ (H →L[ℂ] H) r) :
    ∃ K : Submodule ℂ H, K ≠ ⊥ ∧ K ≠ ⊤ ∧ IsClosed (K : Set H) ∧
      (∀ (A : H →L[ℂ] H), Commute A T → ∀ v ∈ K, A v ∈ K) ∧
      (∀ v ∈ K, (star T) v ∈ K) := by
  let S := T ^ q
  obtain ⟨x, hx⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) S hS
  have hpair : ∃ y ∈ spectrum ℝ S, y ≠ x := by
    by_contra! hc
    exact hn x (CFC.eq_algebraMap_of_spectrum_subset_singleton S x (fun y hy ↦ hc y hy) hS)
  obtain ⟨y, hy, hne⟩ := hpair
  obtain ⟨a, b, ha, hb, hab⟩ :
      ∃ a b : ℝ, a ∈ spectrum ℝ S ∧ b ∈ spectrum ℝ S ∧ a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y, x, hy, hx, h⟩
    · exact ⟨x, y, hx, hy, h⟩
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let f := fun t : ℝ ↦ max (t - c) 0
  let g := fun t : ℝ ↦ max (c - t) 0
  have hf : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  have hg : Continuous g := (continuous_const.sub continuous_id).max continuous_const
  have hf' : cfc f S ≠ 0 := cfc_ne_zero_of_mem hS hf hb (by
    dsimp [f]; rw [max_eq_left (sub_nonneg.mpr hcb.le)]; exact sub_ne_zero.mpr hcb.ne')
  have hg' : cfc g S ≠ 0 := cfc_ne_zero_of_mem hS hg ha (by
    dsimp [g]; rw [max_eq_left (sub_nonneg.mpr hac.le)]; exact sub_ne_zero.mpr hac.ne')
  have hfg : cfc f S * cfc g S = 0 := by
    rw [← cfc_mul f g S hf.continuousOn hg.continuousOn, ← cfc_const_zero ℝ S]
    apply cfc_congr
    intro t _
    rcases le_total t c with h | h
    · simp [f, max_eq_right (sub_nonpos.mpr h)]
    · simp [g, max_eq_right (sub_nonpos.mpr h)]
  let F := cfc f S
  let G := cfc g S
  let K := LinearMap.ker F.toLinearMap
  have hK (A : H →L[ℂ] H) (hA : Commute S A) (v : H) (hv : v ∈ K) : A v ∈ K := by
    change F (A v) = 0
    have he := congrArg (fun U : H →L[ℂ] H ↦ U v) (hA.cfc_real f).eq
    change F (A v) = A (F v) at he
    change F v = 0 at hv
    simpa only [hv, map_zero] using he
  refine ⟨K, ?_, ?_, F.isClosed_ker, ?_, ?_⟩
  · intro hbot
    apply hg'
    ext v
    have hv : G v ∈ K := congrArg (fun U : H →L[ℂ] H ↦ U v) hfg
    change G v = 0
    simpa only [hbot, Submodule.mem_bot] using hv
  · intro htop
    apply hf'
    ext v
    have hv : v ∈ K := by rw [htop]; exact Submodule.mem_top
    exact hv
  · intro A hA
    exact hK A (hA.pow_right q).symm
  · apply hK
    have hT : Commute S T := (Commute.refl T).pow_left q
    simpa only [(show IsSelfAdjoint S from hS).star_eq] using hT.star_star

end Hilbert

end BishopOperators.Rational

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A factorization of `Xⁿ+1` detects a positive logarithmic gain for a
potential bounded below by both the distance to 1 and a positive constant.
The estimate uses a fixed fraction of the roots next to 1. -/

open Complex Polynomial Finset

noncomputable section

namespace HaagerupSchultz

/-- The nth roots of −1, in counterclockwise order from 1. -/
def halfStepRoot (n k : ℕ) : ℂ :=
  exp (2 * (Real.pi : ℂ) * I / n) ^ k * exp ((Real.pi : ℂ) * I / n)

theorem halfStepRoot_as_angle (n k : ℕ) :
    halfStepRoot n k = exp (I * (((2 * (k : ℝ) + 1) * Real.pi / n : ℝ) : ℂ)) := by
  rw [halfStepRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem X_pow_add_one_eq_prod_halfStepRoot {n : ℕ} (hn : 0 < n) :
    (X : ℂ[X]) ^ n + 1 = ∏ k ∈ range n, (X - C (halfStepRoot n k)) := by
  let q : ℂ[X] := X^n - C (-1 : ℂ)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hη : exp ((Real.pi : ℂ)*I/n)^n = -1 := by
    rw [← Complex.exp_nat_mul, show (n : ℂ) * ((Real.pi : ℂ)*I/n) = Real.pi * I by field_simp, Complex.exp_pi_mul_I]
  have hroots := (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_eq hη
  have hq : q = ∏ k ∈ range n, (X - C (halfStepRoot n k)) := by
    rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic (monic_X_pow_sub_C _ hn.ne')]
    change ((nthRoots n (-1 : ℂ)).map (X - C ·)).prod = _
    rw [hroots, Multiset.map_map]
    rfl
  simpa [q] using hq

/-- The angular product before increasing the small factors is exactly 2. -/
theorem prod_norm_one_sub_halfStepRoot {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ range n, ‖1 - halfStepRoot n k‖ = 2 := by
  have h := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_add_one_eq_prod_halfStepRoot hn)
  simp only [eval_add, eval_pow, eval_X, eval_one, one_pow, eval_prod, eval_sub, eval_C] at h
  rw [← norm_prod, ← h]
  norm_num

private theorem root_near_one {p m k : ℕ} (hp : 0 < p) (hm : 0 < m) (hk : k < m) :
    ‖1 - halfStepRoot (p*m) k‖ ≤ 2 * Real.pi / p := by
  rw [norm_sub_rev, halfStepRoot_as_angle]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (by positivity), Nat.cast_mul]
  apply (div_le_div_iff₀ (mul_pos hpR hmR) hpR).mpr
  have h' : (2 * (k : ℝ) + 1) * Real.pi ≤ 2 * m * Real.pi :=
    mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
  nlinarith [mul_le_mul_of_nonneg_right h' hpR.le]

/-- Exponential growth along multiples of one fixed integer. The parameter
`R` may be arbitrarily small and positive. -/
theorem exists_exponential_halfStepRoot_gain {R : ℝ} (hR : 0 < R) :
    ∃ p : ℕ, 0 < p ∧ ∀ m : ℕ, 0 < m →
      (2 : ℝ)^m * 2 ≤ ∏ k ∈ range (p*m), max R ‖1-halfStepRoot (p*m) k‖ := by
  obtain ⟨p,hp⟩ := exists_nat_gt (4 * Real.pi / R)
  have hpR : 0 < (p : ℝ) := lt_trans (by positivity) hp
  have hpN : 0 < p := by exact_mod_cast hpR
  have hsmall : 2 * (2 * Real.pi / p) ≤ R := by
    have hr := (div_lt_iff₀ hR).mp hp
    rw [← mul_div_assoc, div_le_iff₀ hpR]
    nlinarith
  refine ⟨p, hpN, ?_⟩
  intro m hm
  let n := p*m
  let d (k : ℕ) := ‖1 - halfStepRoot n k‖
  have hmn : m ≤ n := by dsimp [n]; nlinarith
  have hgain : ∀ k ∈ range n, (if k < m then (2:ℝ) else 1) * d k ≤ max R (d k) := by
    intro k _
    split_ifs with hk
    · exact ((mul_le_mul_of_nonneg_left (root_near_one hpN hm hk) (by norm_num)).trans hsmall).trans
        (le_max_left _ _)
    · simpa only [one_mul] using le_max_right R (d k)
  have hfilt : (range n).filter (fun k => k < m) = range m := by ext k; simp; omega
  have hcount : (∏ k ∈ range n, if k < m then (2:ℝ) else 1) = (2:ℝ)^m := by
    rw [Finset.prod_ite]
    simp [hfilt]
  calc
    (2:ℝ)^m * 2 = (∏ k ∈ range n, if k < m then (2:ℝ) else 1) * ∏ k ∈ range n, d k := by
      rw [hcount, show (∏ k ∈ range n, d k) = 2 from prod_norm_one_sub_halfStepRoot (Nat.mul_pos hpN hm)]
    _ = _ := Finset.prod_mul_distrib.symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => mul_nonneg (by split_ifs <;> norm_num) (norm_nonneg _)) hgain

end HaagerupSchultz

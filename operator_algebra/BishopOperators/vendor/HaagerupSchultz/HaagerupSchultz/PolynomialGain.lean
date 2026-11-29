import HaagerupSchultz.ShiftedRoots
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Passing from the elementary polynomial identity to an exponential bound on
a supermultiplicative determinant. The operator algebra need not commute. -/

open Polynomial Finset Filter
open scoped ENNReal Topology

namespace HaagerupSchultz

private theorem prod_le_of_supermultiplicative {P : Type*} [CommMonoid P]
    (d : P → ℝ≥0∞) (h1 : 1 ≤ d 1) (hm : ∀ x y, d x * d y ≤ d (x*y))
    {ι : Type*} (s : Finset ι) (f : ι → P) :
    ∏ j ∈ s, d (f j) ≤ d (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using h1
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    apply le_trans _ (hm (f j) (∏ i ∈ s, f i))
    gcongr

/-- A positive lower bound on the shifted determinant, together with the
distance-from-1 bound, forces exponential growth along a fixed progression. -/
theorem polynomial_determinant_exponential_gain {A : Type*} [Ring A] [Algebra ℂ A]
    (d : A → ℝ≥0∞) (h1 : 1 ≤ d 1) (hmul : ∀ x y, d x * d y ≤ d (x*y)) (x : A)
    {R : ℝ} (hR : 0 < R) (hlower : ∀ z : ℂ,
      ENNReal.ofReal (max R ‖1-z‖) ≤ d (x - algebraMap ℂ A z)) :
    ∃ p : ℕ, 0 < p ∧ ∀ m : ℕ, 0 < m →
      ENNReal.ofReal ((2:ℝ)^m * 2) ≤ d (x^(p*m) + 1) := by
  obtain ⟨p,hp,h⟩ := exists_exponential_halfStepRoot_gain hR
  refine ⟨p,hp,?_⟩
  intro m hm
  let n := p*m
  let f (j : ℕ) : ℂ[X] := X - C (halfStepRoot n j)
  let D (q : ℂ[X]) := d (aeval x q)
  have hpD := prod_le_of_supermultiplicative D (by simpa [D] using h1)
    (fun a b => by simpa [D] using hmul (aeval x a) (aeval x b)) (range n) f
  have he : ∏ j ∈ range n, f j = X ^ n + 1 :=
    (X_pow_add_one_eq_prod_halfStepRoot (Nat.mul_pos hp hm)).symm
  rw [he] at hpD
  calc
    ENNReal.ofReal ((2:ℝ)^m * 2) ≤ ENNReal.ofReal (∏ j ∈ range n, max R ‖1 - halfStepRoot n j‖) :=
      ENNReal.ofReal_le_ofReal (h m hm)
    _ = ∏ j ∈ range n, ENNReal.ofReal (max R ‖1 - halfStepRoot n j‖) :=
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => hR.le.trans (le_max_left _ _))
    _ ≤ ∏ j ∈ range n, D (f j) := Finset.prod_le_prod (fun j _ => by simpa [D, f] using hlower (halfStepRoot n j))
    _ ≤ d (x^(p*m) + 1) := by simpa [D,n] using hpD

/-- An exponential lower bound along one progression is incompatible with
subexponential upper bounds on the full sequence. -/
theorem not_eventually_subexponential {u : ℕ → ℝ≥0∞}
    (hgain : ∃ p : ℕ, 0 < p ∧ ∀ m : ℕ, 0 < m →
      ENNReal.ofReal ((2:ℝ)^m * 2) ≤ u (p*m)) :
    ¬ (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      u n ≤ ENNReal.ofReal (Real.exp ((n:ℝ)*δ))) := by
  rintro hall
  obtain ⟨p,hp,hl⟩ := hgain
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hall (Real.log 2 / p) (div_pos hlog hpR))
  let m := N + 1
  have hm : 0 < m := by omega
  have hmN : N ≤ p*m := by dsimp [m]; nlinarith
  have he := (hl m hm).trans (hN (p*m) hmN)
  have hh := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp he
  rw [Nat.cast_mul, show ((p:ℝ)*m)*(Real.log 2 / p) = m*Real.log 2 by field_simp,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  linarith [pow_pos (by norm_num : 0 < (2:ℝ)) m]

end HaagerupSchultz

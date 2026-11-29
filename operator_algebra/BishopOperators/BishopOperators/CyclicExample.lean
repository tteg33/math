import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The continued fraction and the denominator-growth comparison in §5. -/

noncomputable section

open Set Filter
namespace BishopOperators.CyclicExample

/-- The denominator sequence, indexed from the convergent 0/1. -/
def denominator : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 ^ (2 ^ (denominator (n+1)) ^ 4) * denominator (n+1) + denominator n

/-- The digit at position zero is the manuscript's first partial quotient. -/
def digit : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ (2 ^ (denominator (n+1)) ^ 4)

private theorem digit_ge_two (n : ℕ) : 2 ≤ digit n := by
  cases n with
  | zero => decide
  | succ k =>
    change 2 ≤ 2 ^ (2 ^ denominator (k+1) ^ 4)
    exact Nat.succ_le_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by positivity))

theorem denominator_pos (n : ℕ) : 0 < denominator n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn _ =>
    change 0 < digit (n+1) * denominator (n+1) + denominator n
    omega

theorem denominator_strictMono : StrictMono denominator := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => decide
  | succ n =>
    change denominator (n+1) < digit (n+1) * denominator (n+1) + denominator n
    have := Nat.le_mul_of_pos_left (denominator (n+1)) (by have := digit_ge_two (n+1); omega : 0 < digit (n+1))
    have := denominator_pos n
    omega

private abbrev J := Icc (0 : ℝ) 1

private def step (k : ℕ) (x : J) : J :=
  ⟨((digit k : ℝ) + x.val)⁻¹, by
    have hd : 2 ≤ (digit k : ℝ) := by exact_mod_cast digit_ge_two k
    have h : 1 < (digit k : ℝ) + x.val := by linarith [x.property.1]
    exact ⟨(inv_pos.mpr (by linarith)).le, (inv_lt_one_of_one_lt₀ h).le⟩⟩

private def truncation : ℕ → ℕ → J
  | 0, _ => ⟨0, by simp⟩
  | n+1, k => step k (truncation n (k+1))

/-- Compactness of the product of unit intervals realizes all reciprocal-tail
relations at once; each finite prefix is realized by a backwards finite fraction. -/
private theorem tails_exist : ∃ x : ℕ → J, ∀ k, x k = step k (x (k+1)) := by
  let E := fun n : ℕ ↦ {x : ℕ → J | ∀ k < n, x k = step k (x (k+1))}
  have hcont (k : ℕ) : Continuous (step k) := by
    apply Continuous.subtype_mk
    apply Continuous.inv₀ (continuous_const.add continuous_subtype_val)
    intro x
    have h : 2 ≤ (digit k : ℝ) := by exact_mod_cast digit_ge_two k
    change (digit k : ℝ) + x.val ≠ 0
    linarith [x.property.1]
  have hcl (n : ℕ) : IsClosed (E n) := by
    change IsClosed {x : ℕ → J | ∀ k, k < n → _}
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply k) ((hcont k).comp (continuous_apply (k+1)))
  have hne (n : ℕ) : (E n).Nonempty := by
    refine ⟨fun k ↦ truncation (n-k) k, ?_⟩
    intro k hk
    change truncation (n-k) k = step k (truncation (n-(k+1)) (k+1))
    rw [show n-k = (n-(k+1))+1 by omega]
    rfl
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
    (fun _ _ h k hk ↦ h k (by omega)) hne (hcl 0).isCompact hcl
  exact ⟨x, fun k ↦ Set.mem_iInter.mp hx (k+1) k (by omega)⟩

private def tails := Classical.choose tails_exist

private theorem tails_eq (n : ℕ) :
    (tails n : ℝ) = ((digit n : ℝ) + (tails (n+1) : ℝ))⁻¹ :=
  congrArg Subtype.val (Classical.choose_spec tails_exist n)

private theorem tails_bounds (n : ℕ) : (tails n : ℝ) ∈ Ioo 0 1 := by
  have hd : 2 ≤ (digit n : ℝ) := by exact_mod_cast digit_ge_two n
  have h : 1 < (digit n : ℝ) + (tails (n+1) : ℝ) := by linarith [(tails (n+1)).property.1]
  rw [tails_eq n]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h⟩

/-- The angle with the positive simple partial quotients prescribed in §5. -/
def angle : ℝ := tails 0

theorem angle_mem_Ioo : angle ∈ Ioo 0 1 := tails_bounds 0

private def integerPart : ℕ → ℤ
  | 0 => 0
  | n+1 => digit n

private theorem stream_eq (n : ℕ) :
    GenContFract.IntFractPair.stream angle n = some ⟨integerPart n, (tails n : ℝ)⟩ := by
  induction n with
  | zero =>
    have hf : ⌊angle⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨angle_mem_Ioo.1.le, angle_mem_Ioo.2⟩
    have hfr := Int.fract_eq_self.mpr ⟨angle_mem_Ioo.1.le, angle_mem_Ioo.2⟩
    change some (GenContFract.IntFractPair.mk ⌊angle⌋ (Int.fract angle)) = some ⟨0, angle⟩
    rw [hf, hfr]
  | succ n ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih (tails_bounds n).1.ne']
    have he : (tails n : ℝ)⁻¹ = (digit n : ℝ) + (tails (n+1) : ℝ) := by rw [tails_eq, inv_inv]
    have hf : ⌊(tails (n+1) : ℝ)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨(tails_bounds _).1.le, (tails_bounds _).2⟩
    have hfr := Int.fract_eq_self.mpr ⟨(tails_bounds (n+1)).1.le, (tails_bounds _).2⟩
    simp [GenContFract.IntFractPair.of, he, integerPart, hf, hfr]

theorem angle_digit (n : ℕ) :
    (GenContFract.of angle).s.get? n = some ⟨1, (digit n : ℝ)⟩ := by
  simpa only [integerPart, Int.cast_natCast] using
    GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_eq (n+1))

theorem angle_irrational : Irrational angle := by
  rintro ⟨r, hr⟩
  obtain ⟨n, hn⟩ := (GenContFract.terminates_iff_rat angle).mpr ⟨r, hr.symm⟩
  change (GenContFract.of angle).s.get? n = none at hn
  rw [angle_digit] at hn
  cases hn

/-- The partial quotients uniquely specify the real angle in the unit interval. -/
theorem angle_unique {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (hb : ∀ n, (GenContFract.of β).s.get? n = some ⟨1, (digit n : ℝ)⟩) :
    β = angle := by
  have he : GenContFract.of β = GenContFract.of angle := by
    apply GenContFract.ext
    · simp only [GenContFract.of_h_eq_floor,
        Int.floor_eq_zero_iff.mpr ⟨hβ.1.le, hβ.2⟩,
        Int.floor_eq_zero_iff.mpr ⟨angle_mem_Ioo.1.le, angle_mem_Ioo.2⟩]
    · exact Stream'.Seq.ext fun n ↦ (hb n).trans (angle_digit n).symm
  have hconv := GenContFract.of_convergence β
  rw [he] at hconv
  exact tendsto_nhds_unique hconv (GenContFract.of_convergence angle)

/-- These are the actual continuant denominators computed from the real number `angle`. -/
theorem angle_denominator (n : ℕ) :
    (GenContFract.of angle).dens n = (denominator n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [denominator, Nat.cast_one] using (GenContFract.zeroth_den_eq_one (g := GenContFract.of angle))
  | one => exact GenContFract.first_den_eq (angle_digit 0)
  | more n h₀ h₁ =>
    rw [GenContFract.dens_recurrence (angle_digit (n+1)) h₀ h₁]
    change (digit (n+1) : ℝ) * denominator (n+1) + 1 * denominator n =
      ((digit (n+1) * denominator (n+1) + denominator n : ℕ) : ℝ)
    push_cast
    ring

/-- The double logarithm of the next denominator dominates the bound in Ma's criterion. -/
theorem log_log_lower (n : ℕ) :
    (denominator (n+1) : ℝ)^4 * Real.log 2 + Real.log (Real.log 2) ≤
      Real.log (Real.log (denominator (n+2))) := by
  let q := denominator (n+1)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : 2 ^ (2 ^ q ^ 4) ≤ denominator (n+2) := by
    change digit (n+1) ≤ digit (n+1) * q + denominator n
    exact (Nat.le_mul_of_pos_right _ (denominator_pos _)).trans (Nat.le_add_right _ _)
  have hr : (2 : ℝ) ^ (2 ^ q ^ 4 : ℕ) ≤ (denominator (n+2) : ℝ) := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hlog
  push_cast at hlog
  calc
    _ = Real.log ((2 : ℝ) ^ q ^ 4 * Real.log 2) := by
      rw [Real.log_mul (by positivity) h2.ne', Real.log_pow]
      push_cast
      rfl
    _ ≤ _ := Real.log_le_log (by positivity) hlog

private theorem denominator_tail_tendsto :
    Tendsto (fun n : ℕ ↦ denominator (n+1)) atTop atTop :=
  denominator_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)

private theorem denominator_tail_real_tendsto :
    Tendsto (fun n : ℕ ↦ (denominator (n+1) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp denominator_tail_tendsto

/-- Every eventually positive gap function satisfying Ma's double-logarithmic bound is
eventually smaller than the next actual convergent denominator. -/
theorem eventually_exceeds_gap (ψ : ℕ → ℝ) (hψ : ∀ᶠ k in atTop, 1 < ψ k)
    (hO : (fun k : ℕ ↦ Real.log (Real.log (ψ k))) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)^2 * Real.log k)) :
    ∀ᶠ n : ℕ in atTop, ψ (denominator (n+1)) < (denominator (n+2) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp hO
  let d := Real.log 2
  have hd : 0 < d := Real.log_pos (by norm_num)
  filter_upwards [denominator_tail_tendsto.eventually hbound,
    denominator_tail_tendsto.eventually hψ,
    denominator_tail_real_tendsto.eventually (eventually_gt_atTop ((C + |Real.log d|) / d)),
    denominator_tail_real_tendsto.eventually (eventually_gt_atTop 1)] with n hb hpos hlarge hone
  let q : ℝ := denominator (n+1)
  change 1 < q at hone
  change (C + |Real.log d|) / d < q at hlarge
  have hq : (0 : ℝ) < q := by linarith
  have hq' : 1 ≤ q^3 := one_le_pow₀ hone.le
  have hlog := Real.log_nonneg hone.le
  change ‖Real.log (Real.log (ψ (denominator (n+1))))‖ ≤ C * ‖q^2 * Real.log q‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg q) hlog)] at hb
  have hupper : Real.log (Real.log (ψ (denominator (n+1)))) ≤ C * q^3 := by
    refine ((le_abs_self _).trans hb).trans ?_
    calc
      C * (q^2 * Real.log q) ≤ C * (q^2 * q) := by gcongr; exact Real.log_le_self hq.le
      _ = _ := by ring
  have hprod := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hlarge) (pow_pos hq 3)
  have habs := mul_le_mul_of_nonneg_left hq' (abs_nonneg (Real.log d))
  have hlower := log_log_lower n
  change q^4 * d + Real.log d ≤ _ at hlower
  have hcomp : C * q^3 < q^4*d + Real.log d := by
    nlinarith [neg_abs_le (Real.log d)]
  have hnext : 1 < (denominator (n+2) : ℝ) := by
    have hs := denominator_strictMono (Nat.lt_succ_self (n+1))
    have : q < (denominator (n+2) : ℝ) := by dsimp [q]; exact_mod_cast hs
    exact hone.trans this
  exact (Real.log_lt_log_iff (zero_lt_one.trans hpos) (zero_lt_one.trans hnext)).mp
    ((Real.log_lt_log_iff (Real.log_pos hpos) (Real.log_pos hnext)).mp
      (hupper.trans_lt (hcomp.trans_le hlower)))

/-- The sufficient denominator bound from Chamizo et al. fails for the constructed angle. -/
theorem violates_chamizo_bound :
    ¬ (fun n : ℕ ↦ Real.log (denominator (n+2))) =O[atTop]
      (fun n : ℕ ↦ (denominator (n+1) : ℝ) / (Real.log (denominator (n+1)))^3) := by
  intro hO
  obtain ⟨C, hC, hb⟩ := Asymptotics.isBigO_iff'.mp hO
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbad : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hb, denominator_tail_real_tendsto.eventually (eventually_gt_atTop (C / Real.log 2)),
      denominator_tail_real_tendsto.eventually (eventually_gt_atTop (Real.exp 1))] with n h hlarge he
    let q := denominator (n+1)
    change C / Real.log 2 < (q : ℝ) at hlarge
    change Real.exp 1 < (q : ℝ) at he
    have h1 : 1 < (q : ℝ) := (Real.one_lt_exp_iff.mpr zero_lt_one).trans he
    have hl : 1 < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt (by linarith)).mpr he
    have hden : 1 ≤ Real.log (q : ℝ)^3 := one_le_pow₀ hl.le
    change ‖Real.log (denominator (n+2))‖ ≤ C * ‖(q : ℝ) / Real.log (q : ℝ)^3‖ at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / Real.log (q : ℝ)^3)] at h
    have hupper := ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left
      (div_le_self (by positivity : 0 ≤ (q : ℝ)) hden) hC.le)
    have hpow : (q : ℝ)^4 ≤ 2 ^ (q^4) := by exact_mod_cast (q^4).lt_two_pow_self.le
    have hnat : 2 ^ (2 ^ q ^ 4) ≤ denominator (n+2) :=
      (Nat.le_mul_of_pos_right _ (denominator_pos _)).trans (Nat.le_add_right _ _)
    have hr : (2 : ℝ) ^ (2 ^ q ^ 4 : ℕ) ≤ (denominator (n+2) : ℝ) := by exact_mod_cast hnat
    have hlower := Real.log_le_log (by positivity) hr
    rw [Real.log_pow] at hlower
    push_cast at hlower
    have h2 : (q : ℝ)^2 ≤ (q : ℝ)^4 := pow_le_pow_right₀ h1.le (by decide)
    have h3 := mul_le_mul_of_nonneg_right (h2.trans hpow) hd.le
    have h4 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hlarge) (zero_lt_one.trans h1)
    nlinarith
  exact hbad.exists.choose_spec

end BishopOperators.CyclicExample

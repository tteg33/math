import BishopOperators.BishopApproxSimilarityWeights
import BishopOperators.GeneratorDensity

/-! Bounded changes of density conjugate the phase lift of the irrational Bishop operator
to contractions tending strongly, with their adjoints, to the constant-weight rotation. -/

noncomputable section
namespace BishopOperators

open MeasureTheory Filter OAI.Invariant233 L2Multiplication
open scoped ENNReal Topology HaagerupSchultz

private abbrev Symbol := Lp ℂ ∞ (volume : Measure UnitAddCircle)

private def expFunction (h : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℂ) :=
  ⟨fun x => (Real.exp (h x) : ℂ), Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp h.continuous)⟩

private def transferOp (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ)) : rotationAlgebra a :=
  ⟨continuousBaseHom (expFunction h), by
    rw [continuousBaseHom_apply]; exact baseMultiplierLift_mem _ _⟩

private theorem transferOp_neg_mul (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ)) :
    transferOp a (-h) * transferOp a h = 1 := by
  apply Subtype.ext
  change continuousBaseHom (expFunction (-h)) * continuousBaseHom (expFunction h) = 1
  rw [← map_mul]
  have : expFunction (-h) * expFunction h = 1 := by
    ext x
    change (Real.exp (-h x) : ℂ) * (Real.exp (h x) : ℂ) = 1
    norm_cast
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [this, map_one]

private def transferUnit (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ)) : (rotationAlgebra a)ˣ where
  val := transferOp a h
  inv := transferOp a (-h)
  val_inv := by simpa only [neg_neg] using transferOp_neg_mul a (-h)
  inv_val := transferOp_neg_mul a h

private def flatValue (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) : ℂ :=
  ((‖weight x‖ * Real.exp (h (x+a) - h x) : ℝ) : ℂ)

private theorem norm_flatValue (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    ‖flatValue a h x‖ = ‖weight x‖ * Real.exp (h (x+a) - h x) := by
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))

private theorem flatMemLp (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ))
    (hb : ∀ x, ‖weight x‖ * Real.exp (h (x+a) - h x) ≤ 1) :
    MemLp (flatValue a h) ∞ (volume : Measure UnitAddCircle) := by
  apply memLp_top_of_bound _ 1 (Eventually.of_forall (fun x => (norm_flatValue a h x).trans_le (hb x)))
  apply Measurable.aestronglyMeasurable
  exact Complex.continuous_ofReal.measurable.comp (weight_measurable.norm.mul
    (Real.continuous_exp.measurable.comp
      ((h.continuous.comp (continuous_id.add_const a)).measurable.sub h.continuous.measurable)))

private theorem transfer_base_action (h : C(UnitAddCircle, ℝ)) (v : ClassicalSpace) :
    multiplier (ContinuousMap.toLp ∞ volume ℂ (expFunction h)) v =ᵐ[volume]
      fun x => (Real.exp (h x) : ℂ) * v x := by
  filter_upwards [multiplier_coe (ContinuousMap.toLp ∞ volume ℂ (expFunction h)) v,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) volume (expFunction h)] with x hx he
  rw [hx, he]; rfl

private theorem flat_conjugacy_base (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ))
    (s : Symbol) (hs : s =ᵐ[volume] flatValue a h) (v : ClassicalSpace) :
    multiplier (ContinuousMap.toLp ∞ volume ℂ (expFunction (-h)))
      (bishop a (multiplier (ContinuousMap.toLp ∞ volume ℂ (expFunction h)) v)) =
    multiplier s (rotate a v) := by
  let v' : ClassicalSpace := multiplier (ContinuousMap.toLp ∞ volume ℂ (expFunction h)) v
  let hp := measurePreserving_add_right (volume : Measure UnitAddCircle) a
  apply Lp.ext
  filter_upwards [transfer_base_action (-h) (bishop a v'), bishop_apply_ae a v',
    hp.quasiMeasurePreserving.ae_eq_comp (transfer_base_action h v), multiplier_coe s (rotate a v),
    Lp.coeFn_compMeasurePreserving v hp, hs] with x hleft hmid hright hout hrot hsym
  change v' (x+a) = (Real.exp (h (x+a)) : ℂ) * v (x+a) at hright
  change rotate a v x = v (x+a) at hrot
  change (multiplier _ (bishop a v')) x = (multiplier s (rotate a v)) x
  rw [hleft, hmid, hright, hout, hrot, hsym]
  have w : (‖weight x‖ : ℂ) = weight x := by
    simp [weight, Complex.norm_real, Real.norm_of_nonneg (AddCircle.equivIco 1 0 x).property.1]
  simp only [flatValue, Complex.ofReal_mul, w, Real.exp_sub, ContinuousMap.neg_apply,
    Real.exp_neg, Complex.ofReal_inv, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem flat_conjugacy (a : UnitAddCircle) (h : C(UnitAddCircle, ℝ))
    (s : Symbol) (hs : s =ᵐ[volume] flatValue a h) :
    ((transferOp a (-h) : rotationAlgebra a) : PhaseOperator) * phaseLift (bishop a) phaseCoordinate *
      ((transferOp a h : rotationAlgebra a) : PhaseOperator) =
    baseMultiplierLift s * phaseLift (rotate a) phaseCoordinate := by
  change continuousBaseHom _ * _ * continuousBaseHom _ = _
  simp only [continuousBaseHom_apply]
  let M (g : C(UnitAddCircle, ℝ)) : ClassicalSpace →L[ℂ] ClassicalSpace :=
    multiplier (ContinuousMap.toLp ∞ volume ℂ (expFunction g))
  ext1 v
  apply Lp.ext
  filter_upwards [(M (-h)).coeFn_compLpL (phaseLift (bishop a) phaseCoordinate
      ((M h).compLpL 2 volume v)), phaseLift_coe (bishop a) phaseCoordinate ((M h).compLpL 2 volume v),
    (M h).coeFn_compLpL v, (multiplier (E := ℂ) s).coeFn_compLpL
      (phaseLift (rotate a) phaseCoordinate v), phaseLift_coe (rotate a) phaseCoordinate v]
    with x hh hb hh' hs' hr
  change (M (-h)).compLpL 2 volume (phaseLift (bishop a) phaseCoordinate
      ((M h).compLpL 2 volume v)) x = (multiplier (E := ℂ) s).compLpL 2 volume
      (phaseLift (rotate a) phaseCoordinate v) x
  rw [hh, hb, hh', hs', hr, map_smul, map_smul]
  exact congrArg (fun u : ClassicalSpace => phaseCoordinate x • u) (flat_conjugacy_base a h s hs (v x))

set_option maxHeartbeats 1000000 in
private theorem baseMultiplierLift_star (s : Symbol) :
    baseMultiplierLift (star s) = star (baseMultiplierLift s) := by
  let A := multiplier (E := ℂ) s
  have hs : multiplier (E := ℂ) (star s) = A.adjoint := multiplier_star s
  change (multiplier (E := ℂ) (star s)).compLpL 2 volume = (A.compLpL 2 volume).adjoint
  rw [hs]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.adjoint.coeFn_compLpL x, A.coeFn_compLpL y] with t h₁ h₂
  rw [h₁, h₂]; exact A.adjoint_inner_left (y t) (x t)

private theorem baseMultiplierLift_const (c : ℂ) :
    baseMultiplierLift (Lp.const ∞ volume c) = c • (1 : PhaseOperator) := by
  unfold baseMultiplierLift
  rw [multiplier_const, ContinuousLinearMap.smul_compLpL]
  congr 1
  ext1 v
  exact Lp.ext ((1 : ClassicalSpace →L[ℂ] ClassicalSpace).coeFn_compLpL v)

set_option maxHeartbeats 1500000 in
/-- Similar contractions approach the constant-weight model in the strong-star topology.
The similarity operators and their inverses belong to the actual rotation algebra. -/
theorem bishop_approx_normal_similarity (θ : ℝ) (hθ : Irrational θ) :
    let a : UnitAddCircle := θ
    let T : rotationAlgebra a := ⟨_, phaseLift_bishop_mem a⟩
    let U : PhaseOperator := phaseLift (rotate a) phaseCoordinate
    let N : PhaseOperator := (Real.exp (-1) : ℂ) • U
    ∃ C : ℕ → (rotationAlgebra a)ˣ,
      let P (k : ℕ) : PhaseOperator :=
        ((↑(C k)⁻¹ * T * ↑(C k) : rotationAlgebra a) : PhaseOperator)
      (∀ k, ‖P k‖ ≤ 1) ∧
      (∀ v, Tendsto (fun k => P k v) atTop (𝓝 (N v))) ∧
      ∀ v, Tendsto (fun k => star (P k) v) atTop (𝓝 (star N v)) := by
  dsimp only
  let a : UnitAddCircle := θ
  let U := phaseLift (rotate a) phaseCoordinate
  let c : ℂ := Real.exp (-1)
  let hex := exists_bishop_flattening θ hθ
  let h := hex.choose
  have hb (k : ℕ) (x : UnitAddCircle) : ‖weight x‖ * Real.exp (h k (x+a) - h k x) ≤ 1 :=
    hex.choose_spec.1 k x
  have hlim : ∀ᵐ x : UnitAddCircle, Tendsto (fun k => ‖weight x‖ * Real.exp
      (h k (x+a) - h k x)) atTop (𝓝 (Real.exp (-1))) := hex.choose_spec.2
  let s (k : ℕ) : Symbol := (flatMemLp a (h k) (hb k)).toLp _
  have hs (k : ℕ) : s k =ᵐ[volume] flatValue a (h k) := MemLp.coeFn_toLp _
  have hsbound (k : ℕ) : ∀ᵐ x ∂volume, ‖s k x‖ ≤ 1 := by
    filter_upwards [hs k] with x hx
    rw [hx, norm_flatValue]; exact hb k x
  let s₀ : Symbol := Lp.const ∞ volume c
  have hs₀ : s₀ =ᵐ[volume] fun _ => c := Lp.coeFn_const _ _ _
  have hseq : ∀ᵐ x ∂volume, Tendsto (fun k => s k x) atTop (𝓝 (s₀ x)) := by
    filter_upwards [ae_all_iff.mpr hs, hlim, hs₀] with x hx hl hx₀
    simp only [hx, hx₀, flatValue]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hl
  have hself (k : ℕ) : star (s k) = s k := by
    apply Lp.ext
    filter_upwards [hs k, Lp.coeFn_star (s k)] with x hx hstar
    rw [hstar, Pi.star_apply, hx]; exact Complex.conj_ofReal _
  have hstrong (v : LiftedClassicalSpace) :=
    baseMultiplierLift_tendsto hsbound hseq v
  have hsc : baseMultiplierLift s₀ = c • (1 : PhaseOperator) := baseMultiplierLift_const c
  let C k := transferUnit a (h k)
  refine ⟨C, ?_⟩
  let P (k : ℕ) : PhaseOperator := ((transferOp a (-(h k)) : rotationAlgebra a) : PhaseOperator) *
    phaseLift (bishop a) phaseCoordinate * ((transferOp a (h k) : rotationAlgebra a) : PhaseOperator)
  change (∀ k, ‖P k‖ ≤ 1) ∧ (∀ v, Tendsto (fun k => P k v) atTop (𝓝 ((c • U) v))) ∧
      ∀ v, Tendsto (fun k => star (P k) v) atTop (𝓝 (star (c • U) v))
  have hP (k : ℕ) : P k = baseMultiplierLift (s k) * U := flat_conjugacy a (h k) (s k) (hs k)
  have hN : c • U = baseMultiplierLift s₀ * U := by rw [hsc, smul_mul_assoc, one_mul]
  refine ⟨fun k => ?_, fun v => ?_, fun v => ?_⟩
  · rw [hP, CStarRing.norm_mul_mem_unitary _ (phaseLift_rotate_unitary_ambient a)]
    apply (ContinuousLinearMap.norm_compLpL_le (multiplier (E := ℂ) (s k))).trans
    apply (norm_multiplier_le _).trans
    simpa using Lp.norm_le_of_ae_bound zero_le_one (hsbound k)
  · simp only [hP, hN]
    exact hstrong (U v)
  · simp only [hP, hN, star_mul, ← baseMultiplierLift_star, hself]
    have hstar₀ : star s₀ = s₀ := by
      apply Lp.ext
      filter_upwards [hs₀, Lp.coeFn_star s₀] with x hx hstar
      rw [hstar, Pi.star_apply, hx]; exact Complex.conj_ofReal _
    rw [hstar₀]
    exact ((star U).continuous.tendsto _).comp (hstrong v)

end BishopOperators

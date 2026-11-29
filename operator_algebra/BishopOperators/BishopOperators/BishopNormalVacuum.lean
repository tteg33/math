import BishopOperators.GeneratorContinuous
import BishopOperators.BrownRotationCircle
import HaagerupSchultz.NormalizedLogPower
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-! On the constant base fibre, the unweighted phase rotation and its adjoint
act by scalar phase multiplication. This action passes to logarithms. -/

noncomputable section

open MeasureTheory Filter OAI.Invariant233 HaagerupSchultz
open scoped ENNReal Topology HaagerupSchultz CStarAlgebra ComplexOrder

namespace BishopOperators

private abbrev Symbols := C(UnitAddCircle, ℂ)
private abbrev BaseOne : ClassicalSpace := Lp.const 2 volume (1 : ℂ)
private def J : Symbols →L[ℂ] LiftedClassicalSpace :=
  ((ContinuousLinearMap.toSpanSingleton ℂ BaseOne).compLpL 2 volume).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem J_ae (f : Symbols) : J f =ᵐ[volume] fun x => f x • BaseOne := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ BaseOne).coeFn_compLpL
    (ContinuousMap.toLp 2 volume ℂ f), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f]
    with x hx he
  simpa only [J, ContinuousLinearMap.comp_apply, he, ContinuousLinearMap.toSpanSingleton_apply]
    using hx

private theorem J_one : J 1 = phaseVacuum := by
  apply Lp.ext
  filter_upwards [J_ae 1, Lp.coeFn_const 2 (volume : Measure UnitAddCircle) BaseOne] with x hx hv
  simp [phaseVacuum, hx, ContinuousMap.one_apply]

private def char : Symbols := ⟨fun x => (AddCircle.toCircle x : ℂ),
  continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

private def Acts (p : PhaseOperator × Symbols) : Prop := ∀ g : Symbols, p.1 (J g) = J (p.2 * g)

private theorem acts_mul {p q} (hp : Acts p) (hq : Acts q) : Acts (p * q) := by
  intro g
  change p.1 (q.1 (J g)) = J ((p.2 * q.2) * g)
  rw [hq, hp, mul_assoc]

private def symbolPairs : StarSubalgebra ℂ (PhaseOperator × Symbols) where
  carrier := {p | Acts p ∧ Acts (star p)}
  mul_mem' hp hq := ⟨acts_mul hp.1 hq.1, by rw [star_mul]; exact acts_mul hq.2 hp.2⟩
  add_mem' {p q} hp hq := by
    have add {a b : PhaseOperator × Symbols} (ha : Acts a) (hb : Acts b) : Acts (a+b) := by
      intro g
      change a.1 (J g) + b.1 (J g) = J ((a.2 + b.2) * g)
      rw [ha, hb, add_mul, map_add]
    exact ⟨add hp.1 hq.1, by rw [star_add]; exact add hp.2 hq.2⟩
  algebraMap_mem' c := by
    have scalar (b : ℂ) : Acts (algebraMap ℂ (PhaseOperator × Symbols) b) := by
      intro g
      change (algebraMap ℂ PhaseOperator b) (J g) = J (algebraMap ℂ Symbols b * g)
      rw [← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one]
      rfl
    exact ⟨scalar c, by rw [← algebraMap_star_comm]; exact scalar _⟩
  star_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

private instance : IsClosed (symbolPairs : Set (PhaseOperator × Symbols)) := by
  have h : IsClosed {p : PhaseOperator × Symbols | Acts p} := by
    change IsClosed {p : PhaseOperator × Symbols | ∀ g, p.1 (J g) = J (p.2 * g)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) (by fun_prop)
  let st : Continuous (star : PhaseOperator → PhaseOperator) := ContinuousLinearMap.adjoint.continuous
  exact h.inter (h.preimage ((st.comp continuous_fst).prodMk continuous_snd.star))

private theorem rotate_one (a : UnitAddCircle) : rotate a BaseOne = BaseOne := by
  apply Lp.ext
  let h := measurePreserving_add_right (volume : Measure UnitAddCircle) a
  have hc := Lp.coeFn_const 2 (volume : Measure UnitAddCircle) (1 : ℂ)
  filter_upwards [Lp.coeFn_compMeasurePreserving BaseOne h, h.quasiMeasurePreserving.ae_eq_comp hc, hc]
    with x hx hx' hx''
  exact hx.trans (hx'.trans hx''.symm)

private theorem phasePair_mem (a : UnitAddCircle) :
    (phaseLift (rotate a) phaseCoordinate, char) ∈ symbolPairs := by
  let U := phaseLift (rotate a) phaseCoordinate
  have hU := phaseLift_rotate_unitary_ambient a
  have act (g : Symbols) : U (J g) = J (char * g) := by
    apply Lp.ext
    have hz : phaseCoordinate =ᵐ[volume] fun x : UnitAddCircle => (AddCircle.toCircle x : ℂ) :=
      MemLp.coeFn_toLp _
    filter_upwards [phaseLift_coe (rotate a) phaseCoordinate (J g), hz, J_ae g, J_ae (char*g)]
      with x hx hc hg hh
    change U (J g) x = _ at hx
    rw [hx, hc, hg, hh, map_smul, rotate_one, smul_smul]
    rfl
  refine ⟨act, ?_⟩
  intro g
  change (star U) (J g) = J (star char * g)
  have hχ : char * star char = 1 := by
    ext x
    change (AddCircle.toCircle x : ℂ) * star (AddCircle.toCircle x : ℂ) = 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have hv := act (star char * g)
  rw [← mul_assoc, hχ, one_mul] at hv
  rw [← hv, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem hU]; rfl

private theorem norm_J_sq (f : Symbols) : ‖J f‖ ^ 2 = ∫ x : UnitAddCircle, ‖f x‖ ^ 2 := by
  have hn : ‖BaseOne‖ = 1 := by simp [BaseOne, Lp.norm_const, Measure.real]
  have he : inner ℂ (J f) (J f) = ((∫ x : UnitAddCircle, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [J_ae f] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_smul, hn, mul_one, Complex.ofReal_pow]
    rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), he]
  rfl

/-- Lebesgue measure in the phase variable gives normalized angular probability. -/
theorem angularProbability_integral_phase (R : ℝ) (f : ℂ → ℝ) (hf : Measurable f) :
    ∫ w, f w ∂angularProbability R = ∫ x : UnitAddCircle, f ((R : ℂ) * (AddCircle.toCircle x : ℂ)) := by
  rw [angularProbability_integral R f hf, Real.circleAverage_def,
    ← UnitAddCircle.intervalIntegral_preimage 0]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => f (circleMap 0 R t)) Real.two_pi_pos.ne'
  simpa only [zero_add, mul_zero, mul_one, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    circleMap] using h.symm

private theorem map_log_gram {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (X : A) (hX : IsUnit X) :
    φ (CFC.log (star X * X)) = CFC.log (star (φ X) * φ X) := by
  have hu := spectrum.zero_notMem ℝ (hX.star.mul hX)
  have hc : ContinuousOn Real.log (spectrum ℝ (star X * X)) :=
    Real.continuousOn_log.mono fun t ht h => hu (h ▸ ht)
  have hs := IsSelfAdjoint.star_mul_self X
  have hφ : IsSelfAdjoint (φ (star X * X)) := by rw [map_mul, map_star]; exact .star_mul_self _
  rw [CFC.log, φ.map_cfc Real.log _ hc (by fun_prop) hs hφ, map_mul, map_star, CFC.log]

private def logGram {A : Type*} [CStarAlgebra A] (X : A) : A := CFC.log (star X * X)

private theorem closed_logGram_mem {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {X : A} (hX : X ∈ S) : CFC.log (star X * X) ∈ S :=
  cfc_mem (𝕜' := ℂ) Real.log (S.mul_mem (S.star_mem' hX) hX)

set_option maxHeartbeats 700000 in
/-- The normal model's log singular values on the vacuum are precisely the
ordinary logarithms of its scalar phase symbol. -/
theorem normal_shift_vacuum_energy (a : UnitAddCircle) {R : ℝ} (hR : 0 ≤ R)
    (z : ℂ) (hz : R < ‖z‖) [Nontrivial LiftedClassicalSpace] :
    let U := phaseLift (rotate a) phaseCoordinate
    ‖normalizedLogPower (algebraMap ℂ PhaseOperator z - (R : ℂ) • U) 1 phaseVacuum‖ ^ 2 =
      ∫ w, (Real.log ‖z - w‖) ^ 2 ∂angularProbability R := by
  let A := PhaseOperator × Symbols
  let V : A := (phaseLift (rotate a) phaseCoordinate, char)
  let X : A := algebraMap ℂ A z - (R : ℂ) • V
  have hV : V ∈ symbolPairs := phasePair_mem a
  have hX : X ∈ symbolPairs := symbolPairs.sub_mem (symbolPairs.algebraMap_mem z) (symbolPairs.smul_mem hV _)
  have hχ : ‖char‖ ≤ 1 := char.norm_le zero_le_one |>.mpr fun x => (Circle.norm_coe _).le
  have hv : ‖V‖ ≤ 1 := by
    change max ‖phaseLift (rotate a) phaseCoordinate‖ ‖char‖ ≤ 1
    rw [CStarRing.norm_of_mem_unitary (phaseLift_rotate_unitary_ambient a)]
    exact max_le le_rfl hχ
  have hn : ‖(R : ℂ) • V‖ < ‖z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR]
    exact (mul_le_of_le_one_right hR hv).trans_lt hz
  have hu : IsUnit X := spectrum.mem_resolventSet_of_norm_lt (a := (R : ℂ) • V) (k := z) hn
  let j := logGram X
  have hj : j ∈ symbolPairs := closed_logGram_mem symbolPairs hX
  have h1 : j.1 = CFC.log (star X.1 * X.1) := map_log_gram (StarAlgHom.fst ℂ PhaseOperator Symbols) X hu
  have h2 (x : UnitAddCircle) : j.2 x = (Real.log (‖z - (R : ℂ) * (AddCircle.toCircle x : ℂ)‖ ^ 2) : ℂ) := by
    let φ := (ContinuousMap.evalStarAlgHom ℂ ℂ x).comp (StarAlgHom.snd ℂ PhaseOperator Symbols)
    change φ j = _
    rw [show φ j = CFC.log (star (φ X) * φ X) from map_log_gram φ X hu]
    have he : star (φ X) * φ X = algebraMap ℝ ℂ (‖φ X‖ ^ 2) := by
      simp [Complex.conj_mul', Complex.coe_algebraMap]
    rw [he, CFC.log_algebraMap]
    rfl
  have hJ : CFC.log (star X.1 * X.1) phaseVacuum = J j.2 := by
    rw [← h1, ← J_one]
    exact (hj.1 1).trans (by simp)
  change ‖normalizedLogPower X.1 1 phaseVacuum‖ ^ 2 = _
  rw [angularProbability_integral_phase R _ (by fun_prop)]
  simp only [normalizedLogPower, pow_one, Nat.cast_one, mul_one]
  change ‖(2 : ℝ)⁻¹ • (CFC.log (star X.1 * X.1)) phaseVacuum‖ ^ 2 = _
  rw [hJ, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹), mul_pow, norm_J_sq, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (2:ℝ)⁻¹ ^ 2 * ‖j.2 x‖ ^ 2 = (Real.log ‖z - (R:ℂ) * (AddCircle.toCircle x : ℂ)‖) ^ 2
  rw [h2 x, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.log_pow, Nat.cast_ofNat]
  ring

private theorem vacuum_J (f : Symbols) : inner ℂ phaseVacuum (J f) = ∫ x : UnitAddCircle, f x := by
  have hn : ‖BaseOne‖ = 1 := by simp [BaseOne, Lp.norm_const, Measure.real]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (volume : Measure UnitAddCircle) BaseOne, J_ae f]
    with x hx hj
  change phaseVacuum x = BaseOne at hx
  simp only [hx, hj, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, RCLike.ofReal_one, one_pow, mul_one]

/-- Pairs of ambient operators and continuous phase symbols that agree on
every scalar phase section of the constant base fibre, also for their adjoints. -/
abbrev normalSymbolAlgebra : StarSubalgebra ℂ (PhaseOperator × C(UnitAddCircle, ℂ)) := symbolPairs

/-- Closure in operator/symbol norm permits continuous functional calculus. -/
instance : IsClosed (normalSymbolAlgebra : Set (PhaseOperator × C(UnitAddCircle, ℂ))) :=
  inferInstanceAs (IsClosed (symbolPairs : Set (PhaseOperator × Symbols)))

/-- The unweighted phase rotation acts by the scalar phase character on these sections. -/
theorem normalSymbolAlgebra_rotation (a : UnitAddCircle) :
    (phaseLift (rotate a) phaseCoordinate,
      (⟨fun x => (AddCircle.toCircle x : ℂ), continuous_subtype_val.comp AddCircle.continuous_toCircle⟩ :
        C(UnitAddCircle, ℂ))) ∈ normalSymbolAlgebra := phasePair_mem a

/-- The vacuum value of a represented continuous symbol is its Haar integral. -/
theorem normalSymbolAlgebra_vacuum {X : PhaseOperator × C(UnitAddCircle, ℂ)} (h : X ∈ normalSymbolAlgebra) :
    vectorTrace phaseVacuum X.1 = ∫ x : UnitAddCircle, X.2 x := by
  have ha : X.1 phaseVacuum = J X.2 := by rw [← J_one]; exact (h.1 1).trans (by simp)
  change inner ℂ phaseVacuum (X.1 phaseVacuum) = _
  rw [ha, vacuum_J]

end BishopOperators

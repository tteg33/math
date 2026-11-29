import BishopOperators.BishopNormalVacuum

/-! Continuous real test functions and regularized logarithms on the paired
operator/symbol algebra for the unweighted phase rotation. -/

noncomputable section

open MeasureTheory OAI.Invariant233
open scoped CStarAlgebra ComplexOrder HaagerupSchultz

namespace BishopOperators.NormalSymbol

abbrev Pair := PhaseOperator × C(UnitAddCircle, ℂ)

def char : C(UnitAddCircle, ℂ) := ⟨fun x => (AddCircle.toCircle x : ℂ),
  continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

def rotation (a : UnitAddCircle) : Pair := (phaseLift (rotate a) phaseCoordinate, char)

theorem rotation_mem (a : UnitAddCircle) : rotation a ∈ normalSymbolAlgebra := normalSymbolAlgebra_rotation a

theorem norm_rotation_le (a : UnitAddCircle) [Nontrivial LiftedClassicalSpace] : ‖rotation a‖ ≤ 1 := by
  change max ‖phaseLift (rotate a) phaseCoordinate‖ ‖char‖ ≤ 1
  rw [CStarRing.norm_of_mem_unitary (phaseLift_rotate_unitary_ambient a)]
  exact max_le le_rfl (char.norm_le zero_le_one |>.mpr fun x => (Circle.norm_coe _).le)

/-- The exterior scalar-minus-rotation pair is invertible. -/
theorem translate_isUnit (a : UnitAddCircle) {R : ℝ} (hR : 0 ≤ R) (z : ℂ) (hz : R < ‖z‖)
    [Nontrivial LiftedClassicalSpace] : IsUnit (algebraMap ℂ Pair z - (R : ℂ) • rotation a) := by
  have hn : ‖(R : ℂ) • rotation a‖ < ‖z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR]
    exact (mul_le_of_le_one_right hR (norm_rotation_le a)).trans_lt hz
  exact spectrum.mem_resolventSet_of_norm_lt (a := (R:ℂ) • rotation a) (k := z) hn

private def regGram {A : Type*} [CStarAlgebra A] (X : A) (ε : ℝ) : A := CFC.log (star X * X + ε • 1)

private theorem regGram_mem {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {X : A} (hX : X ∈ S) (ε : ℝ) : regGram X ε ∈ S := by
  apply cfc_mem (𝕜' := ℂ) Real.log
  apply S.add_mem (S.mul_mem (S.star_mem' hX) hX)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact S.smul_mem S.one_mem _

/-- The vacuum trace of the regularized logarithm of a represented symbol. -/
theorem regularized_vacuum (X : Pair) (hX : X ∈ normalSymbolAlgebra) (ε : ℝ) (hε : 0 < ε) :
    (vectorTrace phaseVacuum (CFC.log (star X.1 * X.1 + ε • 1))).re =
      ∫ x : UnitAddCircle, Real.log (‖X.2 x‖^2+ε) := by
  let j := regGram X ε
  have hj : j ∈ normalSymbolAlgebra := regGram_mem normalSymbolAlgebra hX ε
  have h1 : j.1 = CFC.log (star X.1 * X.1 + ε • (1 : PhaseOperator)) :=
    Upstream.regularizedLog_map (StarAlgHom.fst ℂ PhaseOperator C(UnitAddCircle, ℂ)) X ε hε
  have h2 (x : UnitAddCircle) : j.2 x = (Real.log (‖X.2 x‖^2+ε) : ℂ) := by
    let φ := (ContinuousMap.evalStarAlgHom ℂ ℂ x).comp (StarAlgHom.snd ℂ PhaseOperator C(UnitAddCircle, ℂ))
    exact (Upstream.regularizedLog_map φ X ε hε).trans (Upstream.regularizedLog_complex (φ X) ε)
  rw [← h1, normalSymbolAlgebra_vacuum hj]
  have hi : ∫ x : UnitAddCircle, j.2 x = ∫ x : UnitAddCircle, (Real.log (‖X.2 x‖^2+ε) : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall h2)
  rw [hi, integral_complex_ofReal, Complex.ofReal_re]

private def oneLog {A : Type*} [CStarAlgebra A] (X : A) : A := (2:ℝ)⁻¹ • CFC.log (star X * X)

private theorem oneLog_mem {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {X : A} (hX : X ∈ S) : oneLog X ∈ S := by
  unfold oneLog
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact S.smul_mem (cfc_mem (𝕜' := ℂ) Real.log (S.mul_mem (S.star_mem' hX) hX)) _

private theorem oneLog_map {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (X : A) (hX : IsUnit X) : φ (oneLog X) = oneLog (φ X) := by
  have hu := spectrum.zero_notMem ℝ (hX.star.mul hX)
  have hc : ContinuousOn Real.log (spectrum ℝ (star X * X)) := Real.continuousOn_log.mono fun t ht h => hu (h ▸ ht)
  have hs := IsSelfAdjoint.star_mul_self X
  have hφ : IsSelfAdjoint (φ (star X * X)) := by rw [map_mul, map_star]; exact .star_mul_self _
  calc
    φ (oneLog X) = (2:ℝ)⁻¹ • φ (CFC.log (star X * X)) := φ.toAlgHom.map_smul_of_tower _ _
    _ = (2:ℝ)⁻¹ • CFC.log (star (φ X) * φ X) := by
      rw [CFC.log, φ.map_cfc Real.log _ hc (by fun_prop) hs hφ, map_mul, map_star, CFC.log]

/-- The real continuous functional calculus in the ambient C*-algebra. -/
def test {A : Type*} [CStarAlgebra A] (f : ℝ → ℝ) (Y : A) : A := cfc f Y

private theorem test_mem {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)]
    (f : ℝ → ℝ) {Y : A} (h : Y ∈ S) : test f Y ∈ S := cfc_mem (𝕜' := ℂ) f h

private theorem test_map {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B)
    (f : ℝ → ℝ) (hf : Continuous f) (Y : A) (hY : IsSelfAdjoint Y) : φ (test f Y) = test f (φ Y) :=
  φ.map_cfc f Y hf.continuousOn (by fun_prop) hY (hY.map φ)

set_option maxHeartbeats 600000 in
/-- The vacuum CFC for the one-step logarithm of a represented invertible
symbol is integration of the same test function of its pointwise log modulus. -/
theorem test_log_vacuum (X : Pair) (hX : X ∈ normalSymbolAlgebra) (hU : IsUnit X)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (vectorTrace phaseVacuum (test f (HaagerupSchultz.normalizedLogPower X.1 1))).re =
    ∫ x : UnitAddCircle, f (Real.log ‖X.2 x‖) := by
  let L := oneLog X
  have hL : IsSelfAdjoint L := (IsSelfAdjoint.all ((2:ℝ)⁻¹)).smul IsSelfAdjoint.log
  let F := StarAlgHom.fst ℂ PhaseOperator C(UnitAddCircle, ℂ)
  have h1 : F L = HaagerupSchultz.normalizedLogPower X.1 1 := by
    rw [show F L = oneLog (F X) from oneLog_map F X hU]
    simp only [HaagerupSchultz.normalizedLogPower, pow_one, Nat.cast_one, mul_one, oneLog]; rfl
  have htest := normalSymbolAlgebra_vacuum (test_mem normalSymbolAlgebra f (oneLog_mem normalSymbolAlgebra hX))
  have fsttest := (test_map F f hf L hL).trans (congrArg (test f) h1)
  change (vectorTrace phaseVacuum (test f _)).re = _
  rw [← fsttest]
  change (vectorTrace phaseVacuum (test f L).1).re = _
  rw [htest]
  have h2 (x : UnitAddCircle) : (test f L).2 x = (f (Real.log ‖X.2 x‖) : ℂ) := by
    let φ := (ContinuousMap.evalStarAlgHom ℂ ℂ x).comp (StarAlgHom.snd ℂ PhaseOperator C(UnitAddCircle, ℂ))
    change φ (test f L) = _
    rw [test_map φ f hf L hL, show φ L = oneLog (φ X) from oneLog_map φ X hU]
    have he : star (φ X) * φ X = algebraMap ℝ ℂ (‖φ X‖ ^ 2) := by simp [Complex.conj_mul', Complex.coe_algebraMap]
    have hl : oneLog (φ X) = algebraMap ℝ ℂ (Real.log ‖φ X‖) := by
      rw [oneLog, he, CFC.log_algebraMap, Real.log_pow, Nat.cast_ofNat]
      change (2:ℝ)⁻¹ • ((2 * Real.log ‖φ X‖ : ℝ) : ℂ) = (Real.log ‖φ X‖ : ℂ)
      rw [Complex.real_smul, ← Complex.ofReal_mul]
      congr 1; ring
    rw [hl, test, cfc_algebraMap]
    rfl
  have hi : ∫ x : UnitAddCircle, (test f L).2 x = ∫ x : UnitAddCircle, (f (Real.log ‖X.2 x‖) : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall h2)
  rw [hi, integral_complex_ofReal, Complex.ofReal_re]

end BishopOperators.NormalSymbol

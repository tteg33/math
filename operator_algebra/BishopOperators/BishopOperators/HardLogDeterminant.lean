import BishopOperators.HardLogConvergence

/-! The determinant of an operator bounded below is already determined by
the ordinary logarithm of its Gram operator. The operator need not be
surjective. -/
noncomputable section
open Filter Set OAI.Invariant233 HaagerupSchultz
open scoped Topology ENNReal CStarAlgebra HaagerupSchultz

namespace BishopOperators

theorem determinant_of_gram_unit {A : Type*} [CStarAlgebra A] (τ : TracialState A) (a : A)
    (hu : IsUnit (star a*a)) : fugledeKadisonDeterminant τ a =
      ENNReal.ofReal (Real.exp ((τ (CFC.log (star a*a))).re/2)) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hp : IsStrictlyPositive (star a*a) := ⟨star_mul_self_nonneg a, hu⟩
  have hc : Continuous (fun x : A => ENNReal.ofReal (Real.exp ((τ x).re/2))) := by
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have ht := hc.continuousAt.tendsto.comp (tendsto_log_add_one_div (star a*a) hp)
  unfold fugledeKadisonDeterminant
  apply le_antisymm
  · apply ge_of_tendsto' ht
    exact fun n => iInf_le _ (⟨1/((n:ℝ)+1), by positivity⟩ : {r : ℝ // 0<r})
  · apply le_iInf
    intro ε
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    exact div_le_div_of_nonneg_right (τ.re_mono (log_le_log_add_smul_one _ hp ε.val ε.property.le)) (by norm_num)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}

/-- The cutoff cost of a comparison with expansive Gram equals its normalized
log-determinant, as a trace in the ambient representation. -/
theorem determinant_expanding_gram (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = vectorTrace Ω a) (N : M)
    (hN : 1 ≤ star (N : H →L[ℂ] H) * (N : H →L[ℂ] H)) :
    fugledeKadisonDeterminant τ N = ENNReal.ofReal (Real.exp
      ((vectorTrace Ω (cfc (fun x : ℝ => Real.log (max 1 x))
      (star (N : H →L[ℂ] H)*(N : H →L[ℂ] H)))).re/2)) := by
  let G : M := star N*N
  let φ : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
  have hG : IsUnit (φ G) := (isStrictlyPositive_one.of_le hN).isUnit
  have hclosed : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) :=
    (inferInstance : IsClosed (M : Set (H →L[ℂ] H)))
  have hunit : IsUnit G := M.toStarSubalgebra.coe_isUnit.mp hG
  have hc : ContinuousOn Real.log (spectrum ℝ G) := Real.continuousOn_log.mono fun x hx hx' => by
    exact spectrum.zero_notMem ℝ hunit (hx' ▸ hx)
  have hmap : φ (CFC.log G) = CFC.log (φ G) := by
    have hself : IsSelfAdjoint G := IsSelfAdjoint.star_mul_self N
    rw [CFC.log, φ.map_cfc Real.log _ hc (by fun_prop) hself (hself.map φ), CFC.log]
  rw [determinant_of_gram_unit τ N hunit, hτ, truncatedGramLog_eq_log hN]
  change ENNReal.ofReal (Real.exp ((vectorTrace Ω (φ (CFC.log G))).re / 2)) = _
  rw [hmap]
  rfl

end BishopOperators

import BishopOperators.Classical
import Mathlib.Analysis.Fourier.AddCircle

/-! Taking Fourier coefficients in the base variable of the phase lift. -/

noncomputable section

open MeasureTheory Filter OAI.Invariant233 L2Multiplication
open scoped ENNReal

namespace BishopOperators

private def circleBasisAt (μ : Measure UnitAddCircle) (hμ : μ = AddCircle.haarAddCircle) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 μ) := hμ ▸ fourierBasis

private theorem circleBasisAt_ae {μ : Measure UnitAddCircle}
    (hμ : μ = AddCircle.haarAddCircle) (k : ℤ) :
    circleBasisAt μ hμ k =ᵐ[μ] fourier k := by
  subst μ
  change fourierBasis k =ᵐ[AddCircle.haarAddCircle] fourier k
  rw [show fourierBasis k = fourierLp 2 k from congrFun coe_fourierBasis k]
  exact coeFn_fourierLp 2 k

private theorem circleVolume : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)

/-- Fourier transform with normalized Haar volume on the circle. -/
def baseFourier : ClassicalSpace ≃ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (circleBasisAt volume circleVolume).repr

theorem baseFourier_apply (f : ClassicalSpace) (k : ℤ) :
    baseFourier f k = ∫ x : UnitAddCircle, fourier (-k) x * f x := by
  rw [baseFourier, HilbertBasis.repr_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circleBasisAt_ae circleVolume k] with x hx
  rw [hx, fourier_neg]
  change f x * _ = _ * f x
  exact mul_comm _ _

theorem baseFourier_const_one : baseFourier (Lp.const 2 volume (1 : ℂ)) =
    lp.single 2 (0 : ℤ) (1 : ℂ) := by
  have he : Lp.const 2 volume (1 : ℂ) = circleBasisAt volume circleVolume 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (volume : Measure UnitAddCircle) (1 : ℂ),
      circleBasisAt_ae circleVolume 0] with x hc hb
    rw [hc, hb, fourier_zero]
    rfl
  rw [he, baseFourier, HilbertBasis.repr_self]

theorem phaseCoordinate_eq_ae :
    phaseCoordinate =ᵐ[volume] fun θ => (AddCircle.toCircle θ : ℂ) := MemLp.coeFn_toLp _

theorem baseFourier_character (f : ClassicalSpace) (k : ℤ) :
    baseFourier (multiplier phaseCoordinate f) k = baseFourier f (k - 1) := by
  rw [baseFourier_apply, baseFourier_apply]
  apply integral_congr_ae
  have hmul : multiplier phaseCoordinate f =ᵐ[volume] fun x => phaseCoordinate x • f x :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder phaseCoordinate f
  filter_upwards [hmul, phaseCoordinate_eq_ae] with x hm hz
  rw [hm, hz, smul_eq_mul, ← fourier_one, ← mul_assoc, ← fourier_add]
  rw [show -k + 1 = -(k - 1) by omega]

private theorem fourier_add_arg (k : ℤ) (x a : UnitAddCircle) :
    fourier k (x + a) = fourier k x * fourier k a := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem baseFourier_rotate (α : UnitAddCircle) (f : ClassicalSpace) (k : ℤ) :
    baseFourier (rotate α f) k = fourier k α * baseFourier f k := by
  rw [baseFourier_apply, baseFourier_apply, ← integral_const_mul]
  let g (x : UnitAddCircle) := fourier k α * (fourier (-k) x * f x)
  change _ = ∫ x, g x
  rw [← integral_add_right_eq_self g α]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume α)]
    with x hx
  change (rotate α f) x = f (x + α) at hx
  have hcancel : fourier k α * fourier (-k) α = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  simp only [hx, g, fourier_add_arg]
  calc
    fourier (-k) x * f (x + α) = (fourier k α * fourier (-k) α) *
        (fourier (-k) x * f (x + α)) := by rw [hcancel, one_mul]
    _ = _ := by ring

/-- Pointwise extension of a unitary between the fibre Hilbert spaces to the
corresponding square-integrable section spaces. -/
def fibreUnitary {X E F : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) : Lp E 2 μ ≃ₗᵢ[ℂ] Lp F 2 μ where
  toFun := e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ
  invFun := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by
    apply Lp.ext
    filter_upwards [e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ f),
      e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hi he
    exact hi.trans <| (congrArg e.symm he).trans (e.symm_apply_apply _)
  right_inv f := by
    apply Lp.ext
    filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ f),
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hi he
    exact hi.trans <| (congrArg e he).trans (e.apply_symm_apply _)
  norm_map' f := by
    simp only [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f] with x hx
    exact (congrArg norm hx).trans (e.norm_map _)

theorem fibreUnitary_ae {X E F : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (f : Lp E 2 μ) :
    fibreUnitary μ e f =ᵐ[μ] fun x => e (f x) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f

end BishopOperators

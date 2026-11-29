import HaagerupSchultz.SpectralTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic.Linarith

/-!
# Trace-norm estimates for logarithmic displacement

The derivative of the operator logarithm on a positive congruence path is
an integral of maps `Y ↦ K(t)* Y K(t)`. The two normalizations below make
this integral contractive in the Hilbert norm of a representing trace vector.
-/

open MeasureTheory Filter OAI.Invariant233
open scoped Topology InnerProductSpace HaagerupSchultz

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private noncomputable def form (x y : H) : (H →L[ℂ] H) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ x).comp ((ContinuousLinearMap.apply ℂ H) y)).restrictScalars ℝ)

private theorem form_gram (x : H) (a : H →L[ℂ] H) :
    form x x (star a * a) = ‖a x‖ ^ 2 := by
  change (inner ℂ x (a.adjoint (a x))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- An integral of normalized two-sided Kraus operators is contractive in the
tracial Hilbert space. The normalization on `K* K` controls the test vector,
and the one on `K K*` controls the image of the trace vector. -/
theorem norm_integral_kraus_le (τ : TracialState M) (Ω : H)
    (hτ : ∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω))
    {Y : H →L[ℂ] H} (hY : Y ∈ M) (K : ℝ → H →L[ℂ] H)
    (hK : ContinuousOn K (Set.Icc 0 1)) (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, K t ∈ M)
    (h₁ : (∫ t in (0 : ℝ)..1, star (K t) * K t) = 1)
    (h₂ : (∫ t in (0 : ℝ)..1, K t * star (K t)) = 1) :
    ‖(∫ t in (0 : ℝ)..1, star (K t) * Y * K t) Ω‖ ≤ ‖Y Ω‖ := by
  let F := fun t => star (K t) * Y * K t
  let G := fun t => star (K t) * K t
  let J := fun t => K t * star (K t)
  let D := star Y * Y
  let P := ∫ t in (0 : ℝ)..1, F t
  let v := P Ω
  have hstar : ContinuousOn (fun t => star (K t)) (Set.Icc 0 1) := continuous_star.comp_continuousOn hK
  have hF : ContinuousOn F (Set.Icc 0 1) := (hstar.mul continuousOn_const).mul hK
  have hG : ContinuousOn G (Set.Icc 0 1) := hstar.mul hK
  have hJ : ContinuousOn J (Set.Icc 0 1) := hK.mul hstar
  have ht (a b : H →L[ℂ] H) (ha : a ∈ M) (hb : b ∈ M) :
      form Ω Ω (a*b) = form Ω Ω (b*a) := by
    have h := τ.tracial (⟨a,ha⟩ : M) (⟨b,hb⟩ : M)
    rw [hτ, hτ] at h
    exact congrArg Complex.re h
  have hpoint (t : ℝ) (htm : t ∈ Set.Icc 0 1) :
      2 * form v Ω (F t) ≤ form v v (G t) + form (D Ω) Ω (J t) := by
    have hleft : form v Ω (F t) = (inner ℂ ((K t) v) (Y ((K t) Ω))).re := by
      change (inner ℂ v ((K t).adjoint (Y ((K t) Ω)))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    have he : form (D Ω) Ω (J t) = ‖Y ((K t) Ω)‖ ^ 2 := by
      have hD : star D = D := by simp [D]
      calc
        form (D Ω) Ω (J t) = form Ω Ω (D * J t) := by
          change (inner ℂ (D Ω) ((J t) Ω)).re = (inner ℂ Ω (D ((J t) Ω))).re
          conv_rhs => arg 1; arg 3; arg 1; rw [← hD]
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = form Ω Ω ((D * K t) * star (K t)) := by simp only [J, mul_assoc]
        _ = form Ω Ω (star (K t) * (D * K t)) :=
          ht _ _ (M.mul_mem (M.mul_mem (M.toStarSubalgebra.star_mem' hY) hY) (hm t htm)) (M.toStarSubalgebra.star_mem' (hm t htm))
        _ = form Ω Ω (star (Y * K t) * (Y * K t)) := by simp only [D, star_mul, mul_assoc]
        _ = _ := form_gram Ω (Y * K t)
    rw [hleft, show form v v (G t) = _ from form_gram v (K t), he]
    have h := norm_sub_sq (𝕜 := ℂ) (K t v) (Y ((K t) Ω))
    change _ = ‖K t v‖ ^ 2 - 2 * (inner ℂ (K t v) (Y ((K t) Ω))).re + _ at h
    linarith [sq_nonneg ‖K t v - Y ((K t) Ω)‖]
  have hcF := (form v Ω).continuous.comp_continuousOn hF
  have hcG := (form v v).continuous.comp_continuousOn hG
  have hcJ := (form (D Ω) Ω).continuous.comp_continuousOn hJ
  have iG : IntervalIntegrable (fun t => form v v (G t)) volume 0 1 := hcG.intervalIntegrable_of_Icc zero_le_one
  have iJ : IntervalIntegrable (fun t => form (D Ω) Ω (J t)) volume 0 1 := hcJ.intervalIntegrable_of_Icc zero_le_one
  have hmono : (∫ t in (0:ℝ)..1, 2 * form v Ω (F t)) ≤
      ∫ t in (0:ℝ)..1, form v v (G t) + form (D Ω) Ω (J t) :=
    intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
    ((continuousOn_const.mul hcF).intervalIntegrable_of_Icc zero_le_one)
    ((hcG.add hcJ).intervalIntegrable_of_Icc zero_le_one) hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iG iJ,
    (form v Ω).intervalIntegral_comp_comm (hF.intervalIntegrable_of_Icc zero_le_one),
    (form v v).intervalIntegral_comp_comm (hG.intervalIntegrable_of_Icc zero_le_one),
    (form (D Ω) Ω).intervalIntegral_comp_comm (hJ.intervalIntegrable_of_Icc zero_le_one),
    show (∫ t in (0 : ℝ)..1, G t) = 1 from h₁, show (∫ t in (0 : ℝ)..1, J t) = 1 from h₂] at hmono
  have hval : form v Ω P = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hone : form v v 1 = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hlast : form (D Ω) Ω 1 = ‖Y Ω‖ ^ 2 :=
    (inner_re_symm (𝕜 := ℂ) (D Ω) Ω).trans (form_gram Ω Y)
  change 2 * form v Ω P ≤ form v v 1 + form (D Ω) Ω 1 at hmono
  rw [hval, hone, hlast] at hmono
  change ‖v‖ ≤ ‖Y Ω‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

end HaagerupSchultz

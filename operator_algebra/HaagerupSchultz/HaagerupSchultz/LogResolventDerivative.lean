import HaagerupSchultz.LogResolvent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The derivative of the operator logarithm on a positive path

Differentiating the affine resolvent formula on a continuously differentiable
strictly positive path gives the integral of the derivative sandwiched between
two resolvents. Joint continuity provides the uniform bound required for
differentiation under this integral.
-/

open Set MeasureTheory Filter
open scoped Ring CStarAlgebra Topology

noncomputable section

namespace HaagerupSchultz.LogResolvent

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem inverse_derivative {f : ℝ → A} {D : A} {x : ℝ}
    (hf : HasDerivAt f D x) (hu : IsUnit (f x)) :
    HasDerivAt (fun y => Ring.inverse (f y)) (-(Ring.inverse (f x) * D * Ring.inverse (f x))) x := by
  have h : HasFDerivAt Ring.inverse _ (f x) := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  simpa [Function.comp_def, ← Ring.inverse_unit hu.unit, hu.unit_spec, mul_assoc] using h.comp_hasDerivAt x hf

private theorem kernel_derivative {H : ℝ → A} {D : A} {x t : ℝ} (hH : HasDerivAt H D x)
    (hp : IsStrictlyPositive (H x)) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun y => (H y - 1) * resolvent (H y) t)
      (resolvent (H x) t * D * resolvent (H x) t) x := by
  let R := resolvent (H x) t
  have hseg : HasDerivAt (fun y => segment (H y) t) (t • D) x :=
    ((hH.sub_const 1).fun_const_smul t).const_add 1
  have hinv := inverse_derivative hseg (isUnit_segment _ hp ht)
  have hid : R + t • ((H x - 1) * R) = 1 := by
    simpa only [R, resolvent, segment, add_mul, one_mul, smul_mul_assoc] using
      Ring.mul_inverse_cancel _ (isUnit_segment _ hp ht)
  have hr : 1 - t • ((H x - 1) * R) = R := sub_eq_iff_eq_add.mpr hid.symm
  convert (hH.sub_const 1).fun_mul hinv using 1
  · rfl
  change R * D * R = D * R + (H x - 1) * -(R * (t • D) * R)
  calc
    R * D * R = (1 - t • ((H x - 1) * R)) * D * R := by rw [hr]
    _ = _ := by simp only [sub_mul, one_mul, mul_neg, mul_smul_comm, smul_mul_assoc, mul_assoc]; abel

/-- Joint continuity of the segment resolvent on any continuous positive path. -/
theorem continuousOn_resolvent_path (H : ℝ → A) (hH : Continuous H)
    (hp : ∀ x, IsStrictlyPositive (H x)) :
    ContinuousOn (fun q : ℝ × ℝ => resolvent (H q.1) q.2) (univ ×ˢ Icc 0 1) := by
  intro q hq
  let f := fun p : ℝ × ℝ => segment (H p.1) p.2
  have hf : Continuous f := by unfold f segment; fun_prop
  have hu := isUnit_segment (H q.1) (hp _) hq.2
  have hi : HasFDerivAt Ring.inverse _ (f q) := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  exact (hi.continuousAt.comp hf.continuousAt).continuousWithinAt

/-- On a continuously differentiable strictly positive path, the derivative of
the operator logarithm is the integral of the sandwiched path derivative. -/
theorem hasDerivAt_log_of_path (H D : ℝ → A) (hH : ∀ y, HasDerivAt H (D y) y)
    (hD : Continuous D) (hp : ∀ y, IsStrictlyPositive (H y)) (x : ℝ) :
    HasDerivAt (fun y => CFC.log (H y))
      (∫ t in (0 : ℝ)..1, resolvent (H x) t * D x * resolvent (H x) t) x := by
  let F := fun y t => (H y - 1) * resolvent (H y) t
  let G := fun y t => resolvent (H y) t * D y * resolvent (H y) t
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun y => (hH y).continuousAt
  have hR := continuousOn_resolvent_path H hcont hp
  have hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 1) :=
    ((hcont.comp continuous_fst).sub continuous_const).continuousOn.mul hR
  have hG : ContinuousOn (Function.uncurry G) (univ ×ˢ Icc 0 1) :=
    (hR.mul (hD.comp continuous_fst).continuousOn).mul hR
  have slice {f : ℝ → ℝ → A} (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 1))
      (y : ℝ) : ContinuousOn (f y) (Icc 0 1) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨mem_univ _, h⟩)
  let S := Icc (x-1) (x+1)
  have hS : S ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hGc : ContinuousOn (Function.uncurry G) (S ×ˢ Icc 0 1) :=
    hG.mono (fun _ h => ⟨mem_univ _, h.2⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hGc
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 1))
    (F := F) (F' := G) (bound := fun _ => C) hS
    (Eventually.of_forall fun y => ((slice hF y).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((slice hF x).intervalIntegrable_of_Icc zero_le_one))
    (((slice hG x).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht y hy => hC (y,t) ⟨hy, Ioc_subset_Icc_self ht⟩))
    (integrable_const C)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht y _ =>
      kernel_derivative (hH y) (hp y) (Ioc_subset_Icc_self ht)))
  simp_rw [log_eq_integral _ (hp _), intervalIntegral.integral_of_le zero_le_one]
  exact hdiff.2

end HaagerupSchultz.LogResolvent

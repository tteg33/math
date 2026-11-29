import OAI.Analysis.IrrationalRotation.Analysis.SeparatingVectorStrongConvergence
import Mathlib.Analysis.Normed.Operator.Completeness

/-! A uniformly bounded sequence in a concrete von Neumann algebra has a strong
operator limit whenever its values on a faithful tracial vector are Cauchy. -/

open Filter OAI.Invariant233
open scoped Topology

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Convergence need only be tested on the vacuum. Both the limiting operator
and its membership in the original von Neumann algebra are conclusions. -/
theorem exists_strongLimit_of_vacuum_cauchy (M : VonNeumannAlgebra H) (Ω : H)
    (hΩ : IsFaithfulTracialVector M Ω) (A : ℕ → H →L[ℂ] H)
    (hA : ∀ n, A n ∈ M) {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C)
    (hc : CauchySeq (fun n => A n Ω)) :
    ∃ L : H →L[ℂ] H, L ∈ M ∧ ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (L x)) := by
  let D (p : ℕ × ℕ) := A p.1 - A p.2
  have hD : ∀ p, D p ∈ M := fun _ => sub_mem (hA _) (hA _)
  have hb : ∀ᶠ p in atTop, ‖D p‖ ≤ C+C := .of_forall fun _ =>
    (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
  have hv : Tendsto (fun p => D p Ω) atTop (𝓝 ((0 : H →L[ℂ] H) Ω)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [D, sub_apply, dist_eq_norm] using
      cauchySeq_iff_tendsto_dist_atTop_0.mp hc
  have hc' (x : H) : CauchySeq (fun n => A n x) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hx := hΩ.strong_tendsto_of_bounded hD (zero_mem M) hv hb x
    simpa [D, dist_eq_norm] using hx.norm
  choose F hF using fun x => cauchySeq_tendsto_of_complete (hc' x)
  have hbA : Bornology.IsBounded (Set.range A) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  let L := ContinuousLinearMap.ofTendstoOfBoundedRange F A (tendsto_pi_nhds.mpr hF) hbA
  refine ⟨L, ?_, hF⟩
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  apply ContinuousLinearMap.ext
  intro x
  have h : ∀ n, B (A n x) = A n (B x) := fun n =>
    congrArg (fun W : H →L[ℂ] H => W x) ((VonNeumannAlgebra.mem_commutant_iff.mp hB) _ (hA n)).symm
  exact tendsto_nhds_unique ((B.continuous.tendsto _).comp (hF x))
    ((hF (B x)).congr (fun n => (h n).symm))

/-- A strong limit of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_of_strongLimit {A : ℕ → H →L[ℂ] H} {L : H →L[ℂ] H}
    (hA : ∀ n, IsSelfAdjoint (A n))
    (hL : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (L x))) : IsSelfAdjoint L := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  apply tendsto_nhds_unique ((hL x).inner tendsto_const_nhds)
  exact (tendsto_const_nhds.inner (hL y)).congr fun n =>
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hA n)) x y).symm

end HaagerupSchultz

import HaagerupSchultz.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.Basic

/-!
# One conull set for the ambient commutant

For each bounded operator `A` on a separable Hilbert space, the pairs `(x,y)`
with nonzero matrix coefficient `⟪A x,y⟫` form an open subset of the
second-countable space `H × H`. A countable subfamily has the same union.
It therefore detects every failure of invariance of any closed subspace.

This gives the common-conull-set step in phase descent. The fixed-operator
fibre identity is an input supplied by the direct-integral argument.
-/

open MeasureTheory Set TopologicalSpace

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SecondCountableTopology H]

/-- A countable subfamily detects all nonzero matrix coefficients. -/
theorem exists_countable_matrix_tests {ι : Type*} (A : ι → H →L[ℂ] H) :
    ∃ s : Set ι, s.Countable ∧ ∀ x y : H,
      (∀ i ∈ s, inner ℂ (A i x) y = 0) → ∀ i, inner ℂ (A i x) y = 0 := by
  classical
  let U (i : ι) : Set (H × H) := {p | inner ℂ (A i p.1) p.2 ≠ 0}
  have hopen (i : ι) : IsOpen (U i) :=
    isOpen_ne_fun (((A i).continuous.comp continuous_fst).inner continuous_snd)
      continuous_const
  obtain ⟨s, hcount, hcover⟩ := isOpen_iUnion_countable U hopen
  refine ⟨s, hcount, ?_⟩
  intro x y hs i
  by_contra hi
  have hm : (x, y) ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i, hi⟩
  rw [← hcover] at hm
  obtain ⟨j, hj, hne⟩ := mem_iUnion₂.mp hm
  exact hne (hs j hj)

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [CompleteSpace H]

/-- Almost-everywhere invariance under each fixed commuting operator gives
almost-everywhere hyperinvariance of the whole closed-subspace field. -/
theorem ae_hyperinvariant_submodule (T : H →L[ℂ] H) (K : Θ → Submodule ℂ H)
    (hclosed : ∀ᵐ θ ∂μ, IsClosed (K θ : Set H))
    (hinv : ∀ A : H →L[ℂ] H, Commute A T →
      ∀ᵐ θ ∂μ, ∀ x ∈ K θ, A x ∈ K θ) :
    ∀ᵐ θ ∂μ, HaagerupSchultz.Hyperinvariant T (K θ) := by
  let J := {A : H →L[ℂ] H // Commute A T}
  obtain ⟨s, hcount, htest⟩ := exists_countable_matrix_tests (fun j : J => j.val)
  have hcommon : ∀ᵐ θ ∂μ, ∀ j ∈ s, ∀ x ∈ K θ, j.val x ∈ K θ :=
    (ae_ball_iff hcount).2 (fun j _ => hinv j.val j.property)
  filter_upwards [hclosed, hcommon] with θ hcl hs
  intro A hA x hx
  have hdouble : (K θ)ᗮᗮ = K θ :=
    (K θ).orthogonal_orthogonal_eq_closure.trans hcl.submodule_topologicalClosure_eq
  rw [← hdouble]
  apply ((K θ)ᗮ.mem_orthogonal' _).2
  intro y hy
  exact htest x y (fun j hj => Submodule.inner_right_of_mem_orthogonal (hs j hj x hx) hy)
    ⟨A, hA⟩

/-- Two arbitrary bounded fields may be placed on either side of the operators.
No projection or field measurability assumptions are needed for this inference. -/
theorem ae_sandwich_zero {ι : Type*} (A : ι → H →L[ℂ] H) (P Q : Θ → H →L[ℂ] H)
    (h : ∀ i, ∀ᵐ θ ∂μ, Q θ * A i * P θ = 0) :
    ∀ᵐ θ ∂μ, ∀ i, Q θ * A i * P θ = 0 := by
  obtain ⟨s, hcount, htest⟩ := exists_countable_matrix_tests A
  have hcommon : ∀ᵐ θ ∂μ, ∀ i ∈ s, Q θ * A i * P θ = 0 :=
    (ae_ball_iff hcount).2 (fun i _ => h i)
  filter_upwards [hcommon] with θ hs
  intro i
  ext x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ (Q θ (A i (P θ x))) y = inner ℂ 0 y
  rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right]
  refine htest (P θ x) ((Q θ).adjoint y) ?_ i
  intro j hj
  have hz := DFunLike.congr_fun (hs j hj) x
  change Q θ (A j (P θ x)) = 0 at hz
  rw [ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_left]

/-- On one conull set the off-diagonal corner vanishes for every member of
the ambient commutant. `P` may be any field of bounded operators. -/
theorem ae_commutant_fibre_invariance (T : H →L[ℂ] H) (P : Θ → H →L[ℂ] H)
    (h : ∀ A : H →L[ℂ] H, Commute A T →
      ∀ᵐ θ ∂μ, (1 - P θ) * A * P θ = 0) :
    ∀ᵐ θ ∂μ, ∀ A : H →L[ℂ] H, Commute A T → (1 - P θ) * A * P θ = 0 := by
  let J := {A : H →L[ℂ] H // Commute A T}
  have hall := ae_sandwich_zero (μ := μ) (fun j : J => j.val) P (fun θ => 1 - P θ)
    (fun j => h j.val j.property)
  filter_upwards [hall] with θ hθ
  exact fun A hA => hθ ⟨A, hA⟩

end BishopOperators

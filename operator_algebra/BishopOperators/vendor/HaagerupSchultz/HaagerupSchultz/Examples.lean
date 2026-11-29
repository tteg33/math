import HaagerupSchultz.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Spectral cuts of a two-dimensional projection

The projection onto the first coordinate of `ℂ²` has eigenvalues zero and one.
With normalized matrix trace, its eigenvalue distribution gives each mass one
half. The spectral projection for any set is explicit, so the cut interface can
be checked on all four possibilities for the two eigenvalues.
-/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ENNReal

namespace HaagerupSchultz.TwoDimensional

abbrev Plane := EuclideanSpace ℂ (Fin 2)

/-- The full algebra of bounded operators on the two-dimensional Hilbert space. -/
def Algebra : VonNeumannAlgebra Plane where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := Set.Subset.antisymm (Set.subset_univ _) Set.subset_centralizer_centralizer

/-- The `i`-th standard unit vector of `ℂ²`. -/
def basisVector (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- The diagonal projection with entries one and zero. -/
def diagonal : Plane →L[ℂ] Plane := rankOne ℂ (basisVector 0) (basisVector 0)

private theorem diagonal_isStarProjection : IsStarProjection diagonal :=
  InnerProductSpace.isStarProjection_rankOne_self (by simp [basisVector])

private theorem diagonal_first : diagonal (basisVector 0) = basisVector 0 := by
  simp [diagonal, basisVector, rankOne_apply]

private theorem diagonal_second : diagonal (basisVector 1) = 0 := by
  simp [diagonal, basisVector, rankOne_apply, EuclideanSpace.inner_single_left]

/-- On projections, this is the normalized trace of a two-by-two matrix. -/
def projectionTrace (A : Algebra) : ℝ≥0∞ :=
  ENNReal.ofReal ((((A.val (basisVector 0)) 0).re + ((A.val (basisVector 1)) 1).re) / 2)

private def half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)

/-- The normalized eigenvalue-counting measure of `diagonal`. -/
def eigenvalueMeasure : Measure ℂ := half • Measure.dirac 0 + half • Measure.dirac 1

private def inAlgebra (A : Plane →L[ℂ] Plane) : Algebra := ⟨A, trivial⟩

private theorem range_hyperinvariant {P : Plane →L[ℂ] Plane}
    (h : ∀ A : Plane →L[ℂ] Plane, Commute A diagonal → Commute A P) :
    Hyperinvariant diagonal P.range := by
  rintro A hA _ ⟨x, rfl⟩
  exact ⟨A x, (DFunLike.congr_fun (h A hA).eq x).symm⟩

/-- Every set admits the required ambient hyperinvariant spectral projection
for this concrete matrix, with its exact normalized trace. -/
theorem hasSpectralCut (s : Set ℂ) :
    HasSpectralCut Algebra diagonal eigenvalueMeasure projectionTrace s := by
  classical
  by_cases h0 : (0 : ℂ) ∈ s <;> by_cases h1 : (1 : ℂ) ∈ s
  · refine ⟨inAlgebra 1, IsStarProjection.one _, range_hyperinvariant (fun A _ => Commute.one_right A), ?_⟩
    simp [inAlgebra, projectionTrace, basisVector, eigenvalueMeasure, h0, h1, half,
      ENNReal.inv_two_add_inv_two]
  · refine ⟨inAlgebra (1 - diagonal), diagonal_isStarProjection.one_sub,
      range_hyperinvariant (fun A h => (Commute.one_right A).sub_right h), ?_⟩
    simp only [inAlgebra, projectionTrace, sub_apply, one_apply_eq_self, diagonal_first, diagonal_second]
    simp [basisVector, eigenvalueMeasure, h0, h1, half]
  · refine ⟨inAlgebra diagonal, diagonal_isStarProjection, range_hyperinvariant (fun _ h => h), ?_⟩
    simp only [inAlgebra, projectionTrace, diagonal_first, diagonal_second]
    simp [basisVector, eigenvalueMeasure, h0, h1, half]
  · refine ⟨inAlgebra 0, IsStarProjection.zero _, range_hyperinvariant (fun A _ => Commute.zero_right A), ?_⟩
    simp [inAlgebra, projectionTrace, eigenvalueMeasure, h0, h1]

/-- The cut at the eigenvalue one has mass one half. -/
theorem singleton_mass : eigenvalueMeasure {1} = ENNReal.ofReal (1 / 2) := by
  simp [eigenvalueMeasure, half]

/-- The general cut-to-subspace theorem specializes without hypotheses for
this two-dimensional matrix and the singleton `{1}`. -/
theorem exists_nontrivial_hyperinvariant :
    ∃ K : Submodule ℂ Plane, IsClosed (K : Set Plane) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      Hyperinvariant diagonal K := by
  have hzero : projectionTrace 0 = 0 := by simp [projectionTrace]
  have hone : projectionTrace 1 = 1 := by norm_num [projectionTrace, basisVector]
  have hpos : 0 < eigenvalueMeasure {1} := by
    rw [singleton_mass, ENNReal.ofReal_pos]
    norm_num
  have hlt : eigenvalueMeasure {1} < 1 := by
    rw [singleton_mass, ENNReal.ofReal_lt_one]
    norm_num
  obtain ⟨P, _, _, _, _, hclosed, hbot, htop, hK⟩ :=
    exists_projection_of_cut (hasSpectralCut {1}) hzero hone hpos hlt
  exact ⟨(P : Plane →L[ℂ] Plane).range, hclosed, hbot, htop, hK⟩

end HaagerupSchultz.TwoDimensional

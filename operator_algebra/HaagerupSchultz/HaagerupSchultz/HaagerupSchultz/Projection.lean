import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The projection used in the Bishop argument

The ambient commutant consists of all bounded operators on the Hilbert space.
The predicate `HasSpectralCut` states precisely the existence and trace conclusion
required from Haagerup–Schultz for one Borel set. Its proof for Brown measure
in an arbitrary finite factor is an external input.
-/

open MeasureTheory
open scoped ENNReal

namespace HaagerupSchultz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every bounded operator commuting with `T` preserves `K`. -/
def Hyperinvariant (T : H →L[ℂ] H) (K : Submodule ℂ H) : Prop :=
  ∀ (A : H →L[ℂ] H), Commute A T → ∀ x ∈ K, A x ∈ K

/-- For a projection, range invariance is exactly the vanishing of the
off-diagonal block from its range to its complementary range. -/
theorem hyperinvariant_range_iff {T P : H →L[ℂ] H} (hP : IsIdempotentElem P) :
    Hyperinvariant T P.range ↔
      ∀ A : H →L[ℂ] H, Commute A T → (1 - P) * A * P = 0 := by
  have block (A : H →L[ℂ] H) :
      (1 - P) * A * P = A * P - P * (A * P) := by
    rw [mul_assoc, sub_mul, one_mul]
  constructor
  · intro h A hA
    rw [block A, sub_eq_zero]
    exact ((ContinuousLinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff hP).mp
      (h A hA)).symm
  · intro h A hA
    have heq := h A hA
    rw [block A, sub_eq_zero] at heq
    exact (ContinuousLinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff hP).mpr heq.symm

/-- Bounded idempotents have closed range. -/
theorem range_isClosed {P : H →L[ℂ] H} (hP : IsIdempotentElem P) :
    IsClosed (P.range : Set H) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range hP

/-- The endpoint projections are exactly the ones with zero or full range. -/
theorem range_ne_bot_top {P : H →L[ℂ] H} (hP : IsIdempotentElem P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) : P.range ≠ ⊥ ∧ P.range ≠ ⊤ := by
  constructor
  · intro hr
    apply h0
    ext x
    have hx : P x ∈ P.range := ⟨x, rfl⟩
    rwa [hr, Submodule.mem_bot] at hx
  · intro hr
    apply h1
    ext x
    apply (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP)).mp
    rw [hr]
    exact Submodule.mem_top

variable [CompleteSpace H]

/-- A projection with ambient hyperinvariant range lies in every concrete
von Neumann algebra containing the operator. -/
theorem projection_mem_of_hyperinvariant {T P : H →L[ℂ] H}
    {M : VonNeumannAlgebra H} (hT : T ∈ M) (hP : IsStarProjection P)
    (hK : Hyperinvariant T P.range) : P ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff hP M).mpr
  intro A hA
  exact hK A ((VonNeumannAlgebra.mem_commutant_iff.mp hA T hT).symm)

/-- The single-set fragment of the Haagerup–Schultz spectral projection theorem
consumed by the application. For a finite factor, use the normalized trace on
projections for `τ` and the Brown measure of `T` for `μ`. -/
def HasSpectralCut (M : VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (μ : Measure ℂ) (τ : M → ℝ≥0∞) (s : Set ℂ) : Prop :=
  ∃ P : M, IsStarProjection (P : H →L[ℂ] H) ∧
    Hyperinvariant T (P : H →L[ℂ] H).range ∧ τ P = μ s

/-- From a supplied spectral cut, strict intermediate mass yields a nonzero,
proper, closed hyperinvariant range with the advertised trace. -/
theorem exists_projection_of_cut {M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    {μ : Measure ℂ} {τ : M → ℝ≥0∞} {s : Set ℂ} (hcut : HasSpectralCut M T μ τ s)
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hpos : 0 < μ s) (hlt : μ s < 1) :
    ∃ P : M, IsStarProjection (P : H →L[ℂ] H) ∧ τ P = μ s ∧
      (P : H →L[ℂ] H) ≠ 0 ∧ (P : H →L[ℂ] H) ≠ 1 ∧
      IsClosed ((P : H →L[ℂ] H).range : Set H) ∧
      (P : H →L[ℂ] H).range ≠ ⊥ ∧ (P : H →L[ℂ] H).range ≠ ⊤ ∧
      Hyperinvariant T (P : H →L[ℂ] H).range := by
  obtain ⟨P, hP, hK, hmass⟩ := hcut
  have hp0 : (P : H →L[ℂ] H) ≠ 0 := by
    intro h
    have he : P = 0 := Subtype.ext h
    exact hpos.ne' (hmass.symm.trans (he ▸ hzero))
  have hp1 : (P : H →L[ℂ] H) ≠ 1 := by
    intro h
    have he : P = 1 := Subtype.ext h
    exact hlt.ne (hmass.symm.trans (he ▸ hone))
  obtain ⟨hbot, htop⟩ := range_ne_bot_top hP.isIdempotentElem hp0 hp1
  exact ⟨P, hP, hmass, hp0, hp1, range_isClosed hP.isIdempotentElem,
    hbot, htop, hK⟩

end HaagerupSchultz

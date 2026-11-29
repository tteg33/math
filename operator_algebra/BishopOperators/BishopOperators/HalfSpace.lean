import BishopOperators.FactorSupport
import BishopOperators.ProjectionSplitting
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Infinite rank in the fibres

Each of a countable family of disjoint nonzero subprojections acts as a
coordinate test on any finite linear relation among their ranges. This proves
infinite dimension after specialization to almost every phase.
-/

namespace BishopOperators.Phase

open MeasureTheory Filter TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Mutually annihilating nonzero idempotents below `P` force infinite rank.
No self-adjointness is required for this algebraic implication. -/
theorem infinite_range_of_disjoint_idempotents (P : E →L[ℂ] E) (Q : ℕ → E →L[ℂ] E)
    (hne : ∀ n, Q n ≠ 0) (hsq : ∀ n, Q n * Q n = Q n)
    (hle : ∀ n, P * Q n = Q n) (hdis : ∀ n m, n ≠ m → Q n * Q m = 0) :
    ¬ FiniteDimensional ℂ P.range := by
  classical
  have hvec (n : ℕ) : ∃ x : E, Q n x ≠ 0 := by
    by_contra! h
    exact hne n (ContinuousLinearMap.ext h)
  choose v hv using hvec
  let w (n : ℕ) := Q n (v n)
  have hw (n : ℕ) : w n ∈ P.range :=
    ⟨w n, congrArg (fun A : E →L[ℂ] E => A (v n)) (hle n)⟩
  have htest (i j : ℕ) : Q i (w j) = if i = j then w j else 0 := by
    split
    next hij =>
      subst j
      exact congrArg (fun A : E →L[ℂ] E => A (v i)) (hsq i)
    next hij =>
      exact congrArg (fun A : E →L[ℂ] E => A (v j)) (hdis i j hij)
  have hind : LinearIndependent ℂ w := by
    apply linearIndependent_iff'.mpr
    intro s g h i hi
    have eq := congrArg (Q i) h
    simp only [map_sum, map_smul, htest, map_zero] at eq
    have hsum : ∑ j ∈ s, g j • (if i = j then w j else 0) = g i • w i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun hnot => (hnot hi).elim
    exact (smul_eq_zero.mp (hsum.symm.trans eq)).resolve_right (hv i)
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite _ (hind.codRestrict P.range hw)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable [SeparableSpace E] [CompleteSpace E] [Nontrivial E]

/-- Pointwise action of a global bounded operator on each square-integrable section. -/
def Represents (A : Lp E 2 μ →L[ℂ] Lp E 2 μ) (F : X → E →L[ℂ] E) : Prop :=
  ∀ ξ : Lp E 2 μ, A ξ =ᵐ[μ] fun x => F x (ξ x)

omit [CompleteSpace E] in
/-- A product relation between represented operators holds between their fields
on a conull set, by testing a countable dense set of constant sections. -/
theorem ae_fibre_mul_eq {A B C : Lp E 2 μ →L[ℂ] Lp E 2 μ}
    {F G K : X → E →L[ℂ] E} (hA : Represents A F) (hB : Represents B G)
    (hC : Represents C K) (hprod : A * B = C) :
    ∀ᵐ x ∂μ, F x * G x = K x := by
  let d := denseSeq E
  have test (i : ℕ) : ∀ᵐ x ∂μ, F x (G x (d i)) = K x (d i) := by
    let ξ := Lp.const 2 μ (d i)
    have hvec : A (B ξ) = C ξ := congrArg (fun T : Lp E 2 μ →L[ℂ] Lp E 2 μ => T ξ) hprod
    filter_upwards [hA (B ξ), hB ξ, hC ξ, Lp.coeFn_const 2 μ (d i)]
      with x hAx hBx hCx hx
    have eq := congrArg (fun f : Lp E 2 μ => f x) hvec
    change ξ x = d i at hx
    simpa only [hAx, hBx, hCx, hx] using eq
  filter_upwards [ae_all_iff.mpr test] with x hx
  apply DFunLike.coe_injective
  exact (F x * G x).continuous.ext_on (denseRange_denseSeq E) (K x).continuous
    (by rintro _ ⟨i, rfl⟩; exact hx i)

/-- The fibre ranks are infinite if a represented global operator contains
countably many disjoint nonzero represented idempotents of the factor. -/
theorem ae_infinite_range (M : VonNeumannAlgebra (Lp E 2 μ))
    (hM : ScalarCentre M) (hD : HasDiagonalCutoffs M)
    {P : Lp E 2 μ →L[ℂ] Lp E 2 μ} {F : X → E →L[ℂ] E} (hP : Represents P F)
    (Q : ℕ → Lp E 2 μ →L[ℂ] Lp E 2 μ) (G : ℕ → X → E →L[ℂ] E)
    (hQ : ∀ n, Represents (Q n) (G n)) (hmem : ∀ n, Q n ∈ M) (hne : ∀ n, Q n ≠ 0)
    (hmeas : ∀ n (v : E), StronglyMeasurable (fun x => G n x v))
    (hsq : ∀ n, Q n * Q n = Q n) (hle : ∀ n, P * Q n = Q n)
    (hdis : ∀ n m, n ≠ m → Q n * Q m = 0) :
    ∀ᵐ x ∂μ, ¬ FiniteDimensional ℂ (F x).range := by
  have hzero : Represents (0 : Lp E 2 μ →L[ℂ] Lp E 2 μ) (fun _ => 0) :=
    fun _ => Lp.coeFn_zero E 2 μ
  have horth : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → G i x * G j x = 0 := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
    · exact (ae_fibre_mul_eq (hQ i) (hQ j) hzero (hdis i j hij)).mono (fun _ h _ => h)
  filter_upwards [horth, ae_all_iff.mpr (fun n => ae_ne_zero M hM hD (hmem n) (hne n)
    (G n) (hmeas n) (hQ n)), ae_all_iff.mpr (fun n =>
    ae_fibre_mul_eq (hQ n) (hQ n) (hQ n) (hsq n)), ae_all_iff.mpr (fun n =>
    ae_fibre_mul_eq hP (hQ n) (hQ n) (hle n))] with x hd hn hi hl
  exact infinite_range_of_disjoint_idempotents (F x) (fun n => G n x) hn hi hl hd

/-- The direct-integral representation needed for members of the factor. -/
def HasMeasurableFields (M : VonNeumannAlgebra (Lp E 2 μ)) : Prop :=
  ∀ A ∈ M, ∃ G : X → E →L[ℂ] E,
    (∀ v : E, StronglyMeasurable (fun x => G x v)) ∧ Represents A G

/-- Every nonzero projection of a represented diffuse factor has infinite
fibre rank almost everywhere. The splitting of the projection is constructed
from the absence of minimal projections. -/
theorem ae_infinite_range_of_diffuse (M : VonNeumannAlgebra (Lp E 2 μ))
    (hM : ScalarCentre M) (hD : HasDiagonalCutoffs M)
    (hFields : HasMeasurableFields M) (hdiff : OAI.Invariant233.IsDiffuseVonNeumannAlgebra M)
    {P : Lp E 2 μ →L[ℂ] Lp E 2 μ} (hPM : P ∈ M) (hproj : IsStarProjection P) (hne : P ≠ 0)
    {F : X → E →L[ℂ] E} (hP : Represents P F) :
    ∀ᵐ x ∂μ, ¬ FiniteDimensional ℂ (F x).range := by
  classical
  obtain ⟨Q, hm, hq, hn, hl, hd⟩ := exists_orthogonal_subprojections hdiff hPM hproj hne
  choose G hG hrep using fun n => hFields (Q n) (hm n)
  exact ae_infinite_range M hM hD hP Q G hrep hm hn hG
    (fun n => (hq n).isIdempotentElem.eq) hl hd

/-- Almost every fibre range and its orthogonal complement are
infinite-dimensional. The exceptional set is common to both conclusions. -/
theorem ae_half_space_of_diffuse (M : VonNeumannAlgebra (Lp E 2 μ))
    (hM : ScalarCentre M) (hD : HasDiagonalCutoffs M)
    (hFields : HasMeasurableFields M) (hdiff : OAI.Invariant233.IsDiffuseVonNeumannAlgebra M)
    {P : Lp E 2 μ →L[ℂ] Lp E 2 μ} (hPM : P ∈ M) (hproj : IsStarProjection P)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) {F : X → E →L[ℂ] E} (hP : Represents P F)
    (hF : ∀ᵐ x ∂μ, IsStarProjection (F x)) :
    ∀ᵐ x ∂μ, (¬ FiniteDimensional ℂ (F x).range) ∧ (¬ FiniteDimensional ℂ (F x).rangeᗮ) := by
  have hcomp : Represents (1 - P) (fun x => 1 - F x) := by
    intro ξ
    filter_upwards [Lp.coeFn_sub ξ (P ξ), hP ξ] with x hx hPx
    change (ξ - P ξ) x = ξ x - F x (ξ x)
    exact hx.trans (congrArg (fun y => ξ x - y) hPx)
  filter_upwards [hF, ae_infinite_range_of_diffuse M hM hD hFields hdiff hPM hproj hP0 hP,
    ae_infinite_range_of_diffuse M hM hD hFields hdiff (sub_mem (one_mem M) hPM) hproj.one_sub
      (sub_ne_zero.mpr (Ne.symm hP1)) hcomp] with x hx hl hr
  refine ⟨hl, ?_⟩
  have heq : (F x).rangeᗮ = (1 - F x).range :=
    (F x).orthogonal_range.trans (by
      rw [hx.isSelfAdjoint.adjoint_eq]
      exact LinearMap.IsIdempotentElem.ker_eq_range_one_sub
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hx.isIdempotentElem))
  rwa [heq]

end BishopOperators.Phase

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.Projection
import OAI.Analysis.IrrationalRotation.Model.OperatorProperties

/-!
# Countably many orthogonal subprojections in a diffuse von Neumann algebra

A nonzero projection in a diffuse algebra cannot be minimal. Iterating this
observation gives a strictly decreasing sequence of nonzero projections.
Successive differences give the orthogonal family needed to prove that the
fibres have infinite rank.
-/

open OAI.Invariant233
open scoped ComplexOrder

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nonzero projection in a diffuse algebra dominates a countably infinite
family of mutually orthogonal nonzero projections in that algebra. -/
theorem exists_orthogonal_subprojections {M : VonNeumannAlgebra H}
    (hdiff : IsDiffuseVonNeumannAlgebra M) {P : H →L[ℂ] H}
    (hPM : P ∈ M) (hP : IsStarProjection P) (hP0 : P ≠ 0) :
    ∃ Q : ℕ → H →L[ℂ] H, (∀ n, Q n ∈ M) ∧ (∀ n, IsStarProjection (Q n)) ∧
      (∀ n, Q n ≠ 0) ∧ (∀ n, P * Q n = Q n) ∧ ∀ n m, n ≠ m → Q n * Q m = 0 := by
  classical
  let D := {q : H →L[ℂ] H // q ∈ M ∧ IsStarProjection q ∧ q ≠ 0}
  have smaller (p : D) : ∃ q : D, q.val < p.val := by
    by_contra h
    apply hdiff p.val
    refine ⟨p.property.1, p.property.2.1, p.property.2.2, ?_⟩
    intro q hqM hq hqp
    by_cases h0 : q = 0
    · exact Or.inl h0
    · right
      by_contra hne
      exact h ⟨⟨q, hqM, hq, h0⟩,
        lt_of_le_of_ne ((hq.le_iff_mul_eq_left p.property.2.1).2 hqp) hne⟩
  choose g hg using smaller
  let R : ℕ → D := Nat.rec ⟨P, hPM, hP, hP0⟩ (fun _ r => g r)
  have hanti : StrictAnti (fun n => (R n).val) :=
    strictAnti_nat_of_succ_lt (fun n => hg (R n))
  have hproj (n : ℕ) := (R n).property.2.1
  have hmul (i j : ℕ) (hij : i ≤ j) : (R i).val * (R j).val = (R j).val :=
    ((hproj j).le_iff_mul_eq_right (hproj i)).mp (hanti.antitone hij)
  let Q (n : ℕ) := (R n).val - (R (n+1)).val
  have hQ (n : ℕ) : IsStarProjection (Q n) :=
    ((hproj (n+1)).le_iff_sub (hproj n)).mp (hanti.antitone (Nat.le_succ n))
  refine ⟨Q, fun n => M.sub_mem (R n).property.1 (R (n+1)).property.1, hQ, ?_, ?_, ?_⟩
  · intro n hz
    exact (hanti (Nat.lt_succ_self n)).ne (sub_eq_zero.mp hz).symm
  · intro n
    change (R 0).val * ((R n).val - (R (n+1)).val) = _
    rw [mul_sub, hmul _ _ (Nat.zero_le n), hmul _ _ (Nat.zero_le (n+1))]
  · have orth (i j : ℕ) (hij : i < j) : Q i * Q j = 0 := by
      dsimp only [Q]
      rw [sub_mul, mul_sub, mul_sub,
        hmul _ _ hij.le, hmul _ _ (hij.le.trans (Nat.le_succ j)),
        hmul _ _ hij, hmul _ _ (Nat.succ_le_succ hij.le), sub_self]
    intro n m hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact orth n m hlt
    · simpa only [star_mul, (hQ n).isSelfAdjoint.star_eq, (hQ m).isSelfAdjoint.star_eq,
        star_zero] using congrArg star (orth m n hgt)

end BishopOperators

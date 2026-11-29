import OAI.Analysis.IrrationalRotation.Analysis.GeneratedVonNeumann
import OAI.Analysis.IrrationalRotation.Model.OperatorProperties

/-! Unitary equivalence of concretely generated von Neumann algebras preserves the
type II₁ property with its specified tracial vector. This allows the Fourier
identification of the Bishop lift to transport the existing rotation-factor theorem. -/

namespace BishopOperators

open OAI.Invariant233 Set
open scoped Pointwise

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem centralizer_conj_image (e : H ≃ₗᵢ[ℂ] K) (s : Set (H →L[ℂ] H)) :
    (e.conjStarAlgEquiv '' s).centralizer = e.conjStarAlgEquiv '' s.centralizer := by
  ext B
  obtain ⟨A, rfl⟩ := e.conjStarAlgEquiv.surjective B
  constructor
  · intro h
    refine ⟨A, ?_, rfl⟩
    intro C hC
    apply e.conjStarAlgEquiv.injective
    change e.conjStarAlgEquiv (_ * _) = e.conjStarAlgEquiv (_ * _)
    rw [map_mul, map_mul]
    exact h (e.conjStarAlgEquiv C) (mem_image_of_mem _ hC)
  · rintro ⟨D, hD, he⟩ _ ⟨C, hC, rfl⟩
    have hDA := e.conjStarAlgEquiv.injective he
    subst D
    change e.conjStarAlgEquiv C * e.conjStarAlgEquiv A = e.conjStarAlgEquiv A * e.conjStarAlgEquiv C
    simpa only [map_mul] using congrArg e.conjStarAlgEquiv (hD C hC)

/-- Conjugating every generator conjugates the whole von Neumann algebra. -/
theorem mem_generated_conj_iff (e : H ≃ₗᵢ[ℂ] K) (s : Set (H →L[ℂ] H))
    (A : H →L[ℂ] H) :
    e.conjStarAlgEquiv A ∈ vonNeumannGenerated (e.conjStarAlgEquiv '' s) ↔
      A ∈ vonNeumannGenerated s := by
  have hs : star (e.conjStarAlgEquiv '' s) = e.conjStarAlgEquiv '' star s := by
    rw [← Set.image_star, ← Set.image_star, Set.image_image, Set.image_image]
    congr 1
    funext x
    exact (map_star e.conjStarAlgEquiv x).symm
  change e.conjStarAlgEquiv A ∈ (vonNeumannGenerated (e.conjStarAlgEquiv '' s) : Set (K →L[ℂ] K)) ↔
    A ∈ (vonNeumannGenerated s : Set (H →L[ℂ] H))
  rw [coe_vonNeumannGenerated, coe_vonNeumannGenerated, hs, ← Set.image_union,
    centralizer_conj_image, centralizer_conj_image]
  constructor
  · rintro ⟨D, hd, he⟩
    exact e.conjStarAlgEquiv.injective he ▸ hd
  · exact Set.mem_image_of_mem _

private theorem conjugate_projection (e : H ≃ₗᵢ[ℂ] K) {P : H →L[ℂ] H}
    (hp : IsStarProjection P) : IsStarProjection (e.conjStarAlgEquiv P) := by
  constructor
  · change e.conjStarAlgEquiv P * e.conjStarAlgEquiv P = _
    simpa only [map_mul] using congrArg e.conjStarAlgEquiv hp.isIdempotentElem.eq
  · change star (e.conjStarAlgEquiv P) = _
    simpa only [map_star] using congrArg e.conjStarAlgEquiv hp.isSelfAdjoint.star_eq

private theorem vectorTrace_conjugate (e : H ≃ₗᵢ[ℂ] K) (v : H) (A : H →L[ℂ] H) :
    vectorTrace (e v) (e.conjStarAlgEquiv A) = vectorTrace v A := by
  simp [vectorTrace, e.inner_map_map]

/-- Transport all parts of the concrete factor property, including faithfulness
and the actual vacuum trace, along an intertwining unitary. -/
theorem factorVector_of_unitary (e : H ≃ₗᵢ[ℂ] K)
    (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) (v : H)
    (hmem : ∀ A : H →L[ℂ] H, e.conjStarAlgEquiv A ∈ N ↔ A ∈ M)
    (hN : IsTypeII1FactorWithVector N (e v)) : IsTypeII1FactorWithVector M v := by
  obtain ⟨⟨hKn, hf⟩, hd, hnorm, htr, hfaith⟩ := hN
  have : Nontrivial K := hKn
  have him (A : H →L[ℂ] H) (ha : A ∈ M) := (hmem A).mpr ha
  refine ⟨⟨e.toEquiv.nontrivial, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A ha hcom
    obtain ⟨c, hc⟩ := hf _ (him A ha) (by
      intro D hd
      obtain ⟨B, rfl⟩ := e.conjStarAlgEquiv.surjective D
      exact (hcom B ((hmem B).mp hd)).map e.conjStarAlgEquiv)
    refine ⟨c, e.conjStarAlgEquiv.injective ?_⟩
    change e.conjStarAlgEquiv A = e.conjStarAlgEquiv (c • 1)
    simpa only [map_smul, map_one] using hc
  · rintro P ⟨hp, hproj, hn, hminimal⟩
    apply hd (e.conjStarAlgEquiv P)
    refine ⟨him P hp, conjugate_projection e hproj,
      fun h => hn (e.conjStarAlgEquiv.injective (h.trans (map_zero _).symm)), ?_⟩
    intro D hD hprojD hDP
    obtain ⟨Q, rfl⟩ := e.conjStarAlgEquiv.surjective D
    have hQ : IsStarProjection Q := by
      rw [← e.conjStarAlgEquiv.symm_apply_apply Q]
      exact conjugate_projection e.symm hprojD
    have hQP : Q * P = Q := e.conjStarAlgEquiv.injective (by
      change e.conjStarAlgEquiv (Q * P) = e.conjStarAlgEquiv Q
      rw [map_mul]
      exact hDP)
    rcases hminimal Q ((hmem Q).mp hD) hQ hQP with he | he
    · exact Or.inl (he ▸ map_zero _)
    · exact Or.inr (congrArg e.conjStarAlgEquiv he)
  · simpa using hnorm
  · intro A B ha hb
    simpa only [← map_mul, vectorTrace_conjugate] using
      htr _ _ (him A ha) (him B hb)
  · intro A ha hpos hz
    apply e.conjStarAlgEquiv.injective
    rw [map_zero]
    apply hfaith _ (him A ha) _ ((vectorTrace_conjugate e v A).trans hz)
    rw [ContinuousLinearMap.isPositive_iff_complex] at hpos ⊢
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa using hpos y

end BishopOperators

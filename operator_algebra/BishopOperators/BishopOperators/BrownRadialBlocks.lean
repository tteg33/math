import BishopOperators.BrownBlockLimits

/-! Specialization of the determinant transport and its convergence to
orthogonal projections onto translated radial subspaces. -/

noncomputable section

open Filter HaagerupSchultz OAI.Invariant233
open scoped Topology ENNReal NNReal

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

private theorem radialLimit (X : ℕ → M) (N : M) (w : ℂ) (r : ℝ≥0)
    (ht : ∀ v, Tendsto (fun n => (radialProjection (X n).property w r : H →L[ℂ] H) v)
      atTop (𝓝 ((radialProjection N.property w r : H →L[ℂ] H) v))) :
    BoundedStrongStarLimit (fun n => radialProjection (X n).property w r) (radialProjection N.property w r) := by
  have h (B : M) : IsSelfAdjoint (radialProjection B.property w r : H →L[ℂ] H) :=
    isStarProjection_starProjection.isSelfAdjoint
  refine ⟨ht, fun v => ?_, 1, fun _ => Submodule.starProjection_norm_le _⟩
  simpa only [fun B => (h B).star_eq] using ht v

theorem paddedRadialBlocks_of_similarity_limit [Nontrivial H]
    (τ : TracialState M) (Ω : H) (hv : ∀ x : M, τ x = vectorTrace Ω x)
    (T N : M) (U : ℕ → Mˣ) (X : ℕ → M)
    (hX : ∀ j, (U j : M)*T*(↑((U j)⁻¹):M) = X j)
    (hS : BoundedStrongStarLimit X N) (w : ℂ) (r : ℝ≥0)
    (hQ : ∀ v, Tendsto (fun n => (radialProjection (X n).property w r : H →L[ℂ] H) v)
      atTop (𝓝 ((radialProjection N.property w r : H →L[ℂ] H) v)))
    (z d c : ℂ) (hd : d ≠ 0) (hc : c ≠ 0)
    (hfull : fugledeKadisonDeterminant τ (T-algebraMap ℂ M z) = fugledeKadisonDeterminant τ (N-algebraMap ℂ M z))
    (hpos : fugledeKadisonDeterminant τ (N-algebraMap ℂ M z) ≠ 0) :
    let p := radialProjection T.property w r
    let P := radialProjection N.property w r
    let A := d • (T-algebraMap ℂ _ z)
    let B := d • (N-algebraMap ℂ _ z)
    fugledeKadisonDeterminant τ (p*A*p+c • (1-p)) = fugledeKadisonDeterminant τ (P*B*P+c • (1-P)) ∧
    fugledeKadisonDeterminant τ ((1-p)*A*(1-p)+c • p) = fugledeKadisonDeterminant τ ((1-P)*B*(1-P)+c • P) := by
  let p (Y : M) := radialProjection Y.property w r
  have hi (Y : M) : IsIdempotentElem (p Y) := Subtype.ext isStarProjection_starProjection.isIdempotentElem.eq
  have rel j : p (X j) * ((U j : M)*p T) = (U j : M)*p T ∧
      p T *((↑((U j)⁻¹):M)*p (X j)) = (↑((U j)⁻¹):M)*p (X j) := by
    rw [← hX j]
    exact radialProjection_similarity_relations T (U j) w r
  have hfix (Y : M) : p Y*(Y*p Y) = Y*p Y := radialProjection_intertwining_relation Y Y Y rfl w r
  exact determinant_paddedBlocks_of_similarity_limit τ Ω hv T N (p T) (p N) U (fun j => p (X j))
    (hi T) (hi N) (fun j => hi (X j)) (hfix T) (hfix N) (fun j => (rel j).1) (fun j => (rel j).2)
    (by simpa only [hX] using hS) (radialLimit X N w r hQ) z d c hd hc hfull hpos

theorem radialQuotient_conjugates_strongStar (T N : M) (U : ℕ → Mˣ) (X : ℕ → M)
    (hX : ∀ j, (U j : M)*T*(↑((U j)⁻¹):M) = X j)
    (hS : BoundedStrongStarLimit X N) (w : ℂ) (r : ℝ≥0)
    (hQ : ∀ v, Tendsto (fun n => (radialProjection (X n).property w r : H →L[ℂ] H) v)
      atTop (𝓝 ((radialProjection N.property w r : H →L[ℂ] H) v))) (z d c : ℂ) :
    let D := fun j => radialBlockTransport T (U j) w r
    let p := radialProjection T.property w r
    let P := radialProjection N.property w r
    let A := d • (T-algebraMap ℂ _ z)
    let B := d • (N-algebraMap ℂ _ z)
    BoundedStrongStarLimit (fun j => (D j : M)*((1-p)*A*(1-p)+c • p)*(↑((D j)⁻¹):M))
      ((1-P)*B*(1-P)+c • P) := by
  let p (Y : M) := radialProjection Y.property w r
  let D := fun j => radialBlockTransport T (U j) w r
  have hh j :
      (D j : M)*((1-p T)*(d • (T-algebraMap ℂ _ z))*(1-p T)+c • p T)*(↑((D j)⁻¹):M) =
      (1-p (X j))*(d • (X j-algebraMap ℂ _ z))*(1-p (X j))+c • p (X j) := by
    rw [←hX j]
    exact (radialBlockTransport_affine T (U j) w r z d c).1
  change BoundedStrongStarLimit (fun j => (D j : M)*((1-p T)*(d • (T-algebraMap ℂ _ z))*(1-p T)+c • p T)*(↑((D j)⁻¹):M)) _
  simp only [hh]
  have LP := radialLimit X N w r hQ
  have LQ := (BoundedStrongStarLimit.const 1).sub LP
  have LB := (hS.sub (BoundedStrongStarLimit.const (algebraMap ℂ _ z))).smul d
  exact (((LQ.mul LB).mul LQ).add (LP.smul c))

end BishopOperators

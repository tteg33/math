import BishopOperators.BrownStrongDeterminant

/-! Algebraic operations on uniformly bounded strongly-* convergent sequences
inside a concrete von Neumann algebra. -/

noncomputable section

open Filter HaagerupSchultz
open scoped Topology

namespace BishopOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Strong-* convergence with a uniform operator norm bound. -/
structure BoundedStrongStarLimit (a : ℕ → M) (b : M) : Prop where
  apply : ∀ v, Tendsto (fun n => (a n : H →L[ℂ] H) v) atTop (𝓝 ((b : H →L[ℂ] H) v))
  adjoint : ∀ v, Tendsto (fun n => star (a n : H →L[ℂ] H) v) atTop (𝓝 (star (b : H →L[ℂ] H) v))
  bounded : ∃ C : ℝ, ∀ n, ‖(a n : H →L[ℂ] H)‖ ≤ C

namespace BoundedStrongStarLimit

variable {a b : ℕ → M} {x y : M}

theorem const (x : M) : BoundedStrongStarLimit (fun _ => x) x :=
  ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, ⟨‖x‖, fun _ => le_rfl⟩⟩

theorem add (h : BoundedStrongStarLimit a x) (k : BoundedStrongStarLimit b y) :
    BoundedStrongStarLimit (fun n => a n + b n) (x+y) := by
  obtain ⟨C,hC⟩ := h.bounded
  obtain ⟨D,hD⟩ := k.bounded
  refine ⟨fun v => (h.apply v).add (k.apply v), fun v => ?_, ⟨C+D, fun n =>
    (norm_add_le (a n : H →L[ℂ] H) (b n : H →L[ℂ] H)).trans (add_le_add (hC n) (hD n))⟩⟩
  change Tendsto (fun n => star ((a n : H →L[ℂ] H) + (b n : H →L[ℂ] H)) v) _ (𝓝 (star ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) v))
  simp only [star_add, add_apply]
  exact (h.adjoint v).add (k.adjoint v)

theorem sub (h : BoundedStrongStarLimit a x) (k : BoundedStrongStarLimit b y) :
    BoundedStrongStarLimit (fun n => a n - b n) (x-y) := by
  obtain ⟨C,hC⟩ := h.bounded
  obtain ⟨D,hD⟩ := k.bounded
  refine ⟨fun v => (h.apply v).sub (k.apply v), fun v => ?_, ⟨C+D, fun n =>
    (norm_sub_le (a n : H →L[ℂ] H) (b n : H →L[ℂ] H)).trans (add_le_add (hC n) (hD n))⟩⟩
  change Tendsto (fun n => star ((a n : H →L[ℂ] H) - (b n : H →L[ℂ] H)) v) _ (𝓝 (star ((x : H →L[ℂ] H) - (y : H →L[ℂ] H)) v))
  simp only [star_sub, sub_apply]
  exact (h.adjoint v).sub (k.adjoint v)

theorem mul (h : BoundedStrongStarLimit a x) (k : BoundedStrongStarLimit b y) :
    BoundedStrongStarLimit (fun n => a n * b n) (x*y) := by
  obtain ⟨C,hC⟩ := h.bounded
  obtain ⟨D,hD⟩ := k.bounded
  refine ⟨fun v => apply_strongly_convergent h.apply hC (k.apply v), fun v => ?_,
    ⟨C*D, fun n => (norm_mul_le (a n : H →L[ℂ] H) (b n : H →L[ℂ] H)).trans
      (mul_le_mul (hC n) (hD n) (norm_nonneg _) ((norm_nonneg _).trans (hC n)))⟩⟩
  change Tendsto (fun n => star ((a n : H →L[ℂ] H) * (b n : H →L[ℂ] H)) v) _ (𝓝 (star ((x : H →L[ℂ] H) * (y : H →L[ℂ] H)) v))
  simp only [star_mul]
  exact apply_strongly_convergent k.adjoint (fun n => by simpa using hD n) (h.adjoint v)

theorem smul (s : ℂ) (h : BoundedStrongStarLimit a x) :
    BoundedStrongStarLimit (fun n => s • a n) (s • x) := by
  simpa only [Algebra.smul_def] using (const (algebraMap ℂ M s)).mul h

end BoundedStrongStarLimit

end BishopOperators

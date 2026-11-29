import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Full central support and nontrivial fibres

A concrete factor acts with scalar centre. A nonzero member has no nonzero
annihilator in the commutant. Applying this twice to the zero and identity
events of a represented operator gives nontrivial fibres almost everywhere.

The direct integral hypothesis below specifies the action of the indicator
multipliers. It is exactly the part of the inclusion of the diagonal algebra
in the commutant that the support argument uses.
-/

namespace BishopOperators.Phase

open MeasureTheory Set Filter TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The centre of the given concrete von Neumann algebra consists of scalars. -/
def ScalarCentre (M : VonNeumannAlgebra H) : Prop :=
  ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

/-- An operator in the commutant cannot annihilate a nonzero element of a factor. -/
theorem commutant_annihilator_eq_zero (M : VonNeumannAlgebra H) (hM : ScalarCentre M)
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hp0 : p ≠ 0) (hq : q ∈ M.commutant)
    (hpq : p * q = 0) : q = 0 := by
  let S : Set H := {y | ∃ a ∈ M, ∃ x : H, y = a (p x)}
  let V := Submodule.span ℂ S
  let K := V.topologicalClosure
  have gen (a : H →L[ℂ] H) (ha : a ∈ M) (x : H) : a (p x) ∈ V :=
    Submodule.subset_span ⟨a, ha, x, rfl⟩
  have inv (b : H →L[ℂ] H) (hb : ∀ a ∈ M, ∀ x : H, b (a (p x)) ∈ V) :
      K ∈ Module.End.invtSubmodule b := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    exact hb a ha x
  have stable (b : H →L[ℂ] H) (hb : b ∈ M) : K ∈ Module.End.invtSubmodule b :=
    inv b (fun a ha x => gen (b * a) (mul_mem hb ha) x)
  have stableComm (b : H →L[ℂ] H) (hb : b ∈ M.commutant) :
      K ∈ Module.End.invtSubmodule b := by
    apply inv
    intro a ha x
    have comm (t : H →L[ℂ] H) (ht : t ∈ M) (v : H) : b (t v) = t (b v) :=
      congrArg (fun B : H →L[ℂ] H => B v) ((VonNeumannAlgebra.mem_commutant_iff.mp hb t ht).symm)
    rw [comm a ha, comm p hp]
    exact gen a ha (b x)
  have : CompleteSpace K := V.isClosed_topologicalClosure.completeSpace_coe
  have projMem : K.starProjection ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    simpa only [Submodule.range_starProjection] using stableComm
  have projComm : K.starProjection ∈ M.commutant := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M.commutant).mpr
    simpa only [VonNeumannAlgebra.commutant_commutant, Submodule.range_starProjection] using stable
  obtain ⟨c, hc⟩ := hM _ projMem projComm
  have fixed (x : H) : (c - 1) • p x = 0 := by
    have hpx : p x ∈ K := V.le_topologicalClosure (by simpa using gen 1 (one_mem M) x)
    have hfix := Submodule.starProjection_eq_self_iff.mpr hpx
    rw [hc] at hfix
    change c • p x = p x at hfix
    rw [sub_smul, one_smul, hfix, sub_self]
  have hcone : c = 1 := by
    by_contra hc'
    apply hp0
    ext x
    exact (smul_eq_zero.mp (fixed x)).resolve_left (sub_ne_zero.mpr hc')
  have hK : K ≤ q.ker := by
    apply V.topologicalClosure_minimal _ q.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    have hqa := VonNeumannAlgebra.mem_commutant_iff.mp hq a ha
    have hqp := (VonNeumannAlgebra.mem_commutant_iff.mp hq p hp).symm.trans hpq
    change q (a (p x)) = 0
    calc
      q (a (p x)) = a (q (p x)) := congrArg (fun B : H →L[ℂ] H => B (p x)) hqa.symm
      _ = a 0 := congrArg a (congrArg (fun B : H →L[ℂ] H => B x) hqp)
      _ = 0 := map_zero a
  ext x
  have hx := K.starProjection_apply_mem x
  rw [hc, hcone, one_smul] at hx
  exact hK hx

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E] [Nontrivial E] [IsFiniteMeasure μ]

/-- Scalar cutoffs act on the phase variable and belong to the commutant of `M`. -/
def HasDiagonalCutoffs (M : VonNeumannAlgebra (Lp E 2 μ)) : Prop :=
  ∀ s : Set X, MeasurableSet s → ∃ q ∈ M.commutant,
    ∀ ξ : Lp E 2 μ, q ξ =ᵐ[μ] s.indicator (fun x => ξ x)

omit [CompleteSpace E] in
/-- Strong measurability on individual vectors suffices to test equality with a
fixed operator. In particular no operator-norm measurability is required. -/
theorem measurableSet_fibre_eq (F : X → E →L[ℂ] E)
    (hF : ∀ v : E, StronglyMeasurable (fun x => F x v)) (b : E →L[ℂ] E) :
    MeasurableSet {x | F x = b} := by
  let d := denseSeq E
  have heq : {x | F x = b} = ⋂ n : ℕ, {x | F x (d n) = b (d n)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n
      rw [h]
    · intro h
      apply DFunLike.coe_injective
      exact (F x).continuous.ext_on (denseRange_denseSeq E) b.continuous
        (by rintro _ ⟨n, rfl⟩; exact h n)
  rw [heq]
  exact MeasurableSet.iInter (fun n => (hF (d n)).measurableSet_eq_fun stronglyMeasurable_const)

/-- A nonzero operator represented over a factor has nonzero fibres almost everywhere. -/
theorem ae_ne_zero (M : VonNeumannAlgebra (Lp E 2 μ))
    (hM : ScalarCentre M) (hD : HasDiagonalCutoffs M)
    {P : Lp E 2 μ →L[ℂ] Lp E 2 μ} (hP : P ∈ M) (hP0 : P ≠ 0)
    (F : X → E →L[ℂ] E) (hF : ∀ v : E, StronglyMeasurable (fun x => F x v))
    (hrep : ∀ ξ : Lp E 2 μ, P ξ =ᵐ[μ] fun x => F x (ξ x)) :
    ∀ᵐ x ∂μ, F x ≠ 0 := by
  let s : Set X := {x | F x = 0}
  obtain ⟨q, hq, hcut⟩ := hD s (measurableSet_fibre_eq F hF 0)
  have hpq : P * q = 0 := by
    ext1 ξ
    apply Lp.ext
    filter_upwards [hrep (q ξ), hcut ξ, (Lp.coeFn_zero (E := E) (p := 2) (μ := μ))]
      with x hPx hqx h0x
    change (P (q ξ)) x = (0 : Lp E 2 μ) x
    rw [hPx, hqx, h0x]
    by_cases hx : x ∈ s
    · change F x = 0 at hx
      simp [hx]
    · simp [Set.indicator_of_notMem hx]
  have hq0 := commutant_annihilator_eq_zero M hM hP hP0 hq hpq
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let ξ := Lp.const 2 μ v
  have hc := hcut ξ
  rw [hq0, zero_apply] at hc
  filter_upwards [hc, Lp.coeFn_const 2 μ v, (Lp.coeFn_zero (E := E) (p := 2) (μ := μ))]
    with x hcx hvx h0x
  intro hx
  have hxs : x ∈ s := hx
  rw [Set.indicator_of_mem hxs, h0x] at hcx
  exact hv (hvx.symm.trans hcx.symm)

/-- Nontrivial fibres, from the factor property and the actual action of the
localized multipliers. Applied to an orthogonal projection, this excludes both
endpoint projections on a single conull set. -/
theorem ae_ne_zero_and_ne_one (M : VonNeumannAlgebra (Lp E 2 μ))
    (hM : ScalarCentre M) (hD : HasDiagonalCutoffs M)
    {P : Lp E 2 μ →L[ℂ] Lp E 2 μ} (hP : P ∈ M) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    (F : X → E →L[ℂ] E) (hF : ∀ v : E, StronglyMeasurable (fun x => F x v))
    (hrep : ∀ ξ : Lp E 2 μ, P ξ =ᵐ[μ] fun x => F x (ξ x)) :
    ∀ᵐ x ∂μ, F x ≠ 0 ∧ F x ≠ 1 := by
  have hm : 1 - P ∈ M := sub_mem (one_mem M) hP
  have hG (v : E) : StronglyMeasurable (fun x => (1 - F x) v) :=
    stronglyMeasurable_const.sub (hF v)
  have hcomp (ξ : Lp E 2 μ) : (1 - P) ξ =ᵐ[μ] fun x => (1 - F x) (ξ x) := by
    filter_upwards [Lp.coeFn_sub ξ (P ξ), hrep ξ] with x hx hPx
    change (ξ - P ξ) x = ξ x - F x (ξ x)
    exact hx.trans (congrArg (fun y => ξ x - y) hPx)
  filter_upwards [ae_ne_zero M hM hD hP hP0 F hF hrep,
    ae_ne_zero M hM hD hm (sub_ne_zero.mpr (Ne.symm hP1)) _ hG hcomp] with x h0 h1
  exact ⟨h0, fun h => h1 (sub_eq_zero.mpr h.symm)⟩

end BishopOperators.Phase

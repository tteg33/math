import BishopOperators.HalfPlaneCompression
import Mathlib.Tactic.NoncommRing

/-! Exact transport of the quotient of an upper triangular operator by a
similarity. The transport acts in the original algebra on both diagonal blocks. -/

noncomputable section

namespace BishopOperators

section Ring

variable {A : Type*} [Ring A]

private def blockTransfer (c p p' : A) : A := c * p + (1 - p') * c

private theorem complement_mul_intertwiner {c p p' : A} (h : p' * (c * p) = c * p) :
    (1 - p') * c * p = 0 := by rw [mul_assoc, sub_mul, one_mul, h, sub_self]

private theorem blockTransfer_inverse {c d p p' : A}
    (hcd : c * d = 1) (hp : IsIdempotentElem p) (hp' : IsIdempotentElem p')
    (hc : p' * (c * p) = c * p) (hd : p * (d * p') = d * p') :
    blockTransfer c p p' * blockTransfer d p' p = 1 := by
  let q := 1 - p
  let q' := 1 - p'
  have hpq : p * q = 0 := by simp only [q, mul_sub, mul_one, hp.eq, sub_self]
  have hqp : q' * p' = 0 := by simp only [q', sub_mul, one_mul, hp'.eq, sub_self]
  have hdrop : (q' * c) * q = q' * c := by rw [show q = 1-p from rfl, mul_sub, mul_one,
    complement_mul_intertwiner hc, sub_zero]
  change (c*p + q'*c) * (d*p' + q*d) = 1
  calc
    _ = c * (p * (d * p')) + c * (p*q) * d + q' * (c*d) * p' + ((q'*c)*q)*d := by noncomm_ring
    _ = p'+q' := by rw [hd, ← mul_assoc, hcd, one_mul, hpq, mul_zero, zero_mul,
      add_zero, mul_one, hqp, add_zero, hdrop, mul_assoc, hcd, mul_one]
    _ = 1 := by dsimp [q']; abel

/-- An invertible transport acting as c on the invariant subspace and its
quotient map on the complementary subspace. The hypotheses identify p' as
the range projection after applying c. -/
def blockTransportUnit (c : Aˣ) {p p' : A} (hp : IsIdempotentElem p) (hp' : IsIdempotentElem p')
    (hc : p' * ((c : A) * p) = (c : A) * p)
    (hd : p * ((↑(c⁻¹) : A) * p') = (↑(c⁻¹) : A) * p') : Aˣ where
  val := blockTransfer c p p'
  inv := blockTransfer (↑(c⁻¹) : A) p' p
  val_inv := blockTransfer_inverse (Units.mul_inv c) hp hp' hc hd
  inv_val := blockTransfer_inverse (Units.inv_mul c) hp' hp hd hc

private theorem blockTransfer_eqs {c p p' : A}
    (hp : IsIdempotentElem p) (hp' : IsIdempotentElem p') (hc : p' * (c*p) = c*p) :
    blockTransfer c p p' * p = p' * blockTransfer c p p' ∧
    blockTransfer c p p' * (1-p) = (1-p')*c ∧ (1-p')*blockTransfer c p p' = (1-p')*c := by
  have hcp := complement_mul_intertwiner hc
  have hpq : p*(1-p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
  have hpq' : p'*(1-p') = 0 := by rw [mul_sub, mul_one, hp'.eq, sub_self]
  have hdup : (1-p')*(1-p') = 1-p' := hp'.one_sub.eq
  unfold blockTransfer
  constructor
  · rw [add_mul, hcp, add_zero, mul_assoc, hp.eq, mul_add, hc, ← mul_assoc p', hpq', zero_mul, add_zero]
  constructor
  · rw [add_mul, mul_assoc c p, hpq, mul_zero, zero_add, mul_sub, mul_one, hcp, sub_zero]
  · rw [mul_add, ← mul_assoc _ c, hcp, zero_add, ← mul_assoc, hdup]

/-- Equality in the full algebra for the complementary diagonal block,
with arbitrary scalar padding on the invariant block. -/
theorem blockTransportUnit_quotient {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 A]
    (c : Aˣ) {p p' : A} (hp : IsIdempotentElem p) (hp' : IsIdempotentElem p')
    (hc : p' * ((c : A) * p) = (c : A) * p)
    (hd : p * ((↑(c⁻¹) : A) * p') = (↑(c⁻¹) : A) * p')
    (T : A) (hT : p*(T*p) = T*p) (k : 𝕜) :
    let U := blockTransportUnit c hp hp' hc hd
    (↑U : A) * ((1-p)*T*(1-p) + k • p) * (↑(U⁻¹) : A) =
      (1-p')*((c:A)*T*(↑(c⁻¹):A))*(1-p') + k • p' := by
  let C : A := c
  let D : A := ↑(c⁻¹)
  let T' := C*T*D
  let q := 1-p
  let q' := 1-p'
  let U := blockTransportUnit c hp hp' hc hd
  have hdc : D*C = 1 := Units.inv_mul c
  have hcp : q'*C*p = 0 := complement_mul_intertwiner hc
  have hCq : q'*C*q = q'*C := by change q'*C*(1-p) = _; rw [mul_sub, mul_one, hcp, sub_zero]
  have hTp : q'*T'*p' = 0 := by
    calc
      q'*T'*p' = (q'*C)*T*(D*p') := by dsimp [T']; noncomm_ring
      _ = (q'*C)*T*(p*(D*p')) := by rw [hd]
      _ = (q'*C)*(T*p)*(D*p') := by noncomm_ring
      _ = (q'*C)*(p*(T*p))*(D*p') := by rw [hT]
      _ = ((q'*C*p)*(T*p))*(D*p') := by noncomm_ring
      _ = 0 := by rw [hcp, zero_mul, zero_mul]
  have hTq : q'*T'*q' = q'*T' := by change q'*T'*(1-p') = _; rw [mul_sub, mul_one, hTp, sub_zero]
  have hTC : T'*C = C*T := by change C*T*D*C = _; rw [mul_assoc (C*T), hdc, mul_one]
  obtain ⟨hUp, hUq, hqU⟩ := blockTransfer_eqs hp hp' hc
  change (U:A)*p = p'*(U:A) at hUp
  change (U:A)*q = q'*C at hUq
  change q'*(U:A) = q'*C at hqU
  have hb : (U:A)*(q*T*q) = (q'*T'*q')*(U:A) := by
    calc
      _ = ((U:A)*q)*T*q := by noncomm_ring
      _ = q'*(C*T)*q := by rw [hUq, mul_assoc q']
      _ = (q'*T')*C*q := by rw [← hTC, mul_assoc q' T' C]
      _ = ((q'*T')*q')*C*q := congrArg (fun X => X*C*q) hTq.symm
      _ = q'*T'*(q'*C*q) := by noncomm_ring
      _ = (q'*T')*(q'*(U:A)) := by rw [hCq, hqU]
      _ = (q'*T'*q')*(U:A) := by noncomm_ring
  change (U:A)*(q*T*q + k • p)*(↑(U⁻¹):A) = q'*T'*q' + k • p'
  rw [mul_add, hb, mul_smul_comm, hUp, ← smul_mul_assoc, ← add_mul, mul_assoc, Units.mul_inv, mul_one]

end Ring

end BishopOperators

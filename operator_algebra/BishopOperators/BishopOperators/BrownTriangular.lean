import BishopOperators.BrownRotationProduct

/-!
# Determinants of upper triangular blocks

An invariant idempotent decomposes an element into two diagonal corners and
one square-zero corner. The latter contributes a unipotent factor of determinant
one. The diagonal block formula includes singular diagonal blocks.
-/

noncomputable section

open OAI.Invariant233
open scoped ENNReal

namespace BishopOperators

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

private theorem determinant_one_eq_one (τ : TracialState A) :
    fugledeKadisonDeterminant τ (1 : A) = 1 := by
  simpa using determinant_pow τ (1 : A) 0

/-- An off-diagonal unipotent has determinant one. -/
theorem determinant_unipotent_corner (τ : TracialState A) (p a : A) (hp : p*p=p) :
    fugledeKadisonDeterminant τ (1 + p*a*(1-p)) = 1 := by
  let q := 1-p
  let n := p*a*q
  let u := p-q
  have hsum : p+q=1 := by dsimp [q]; abel
  have hq : q*q=q := by dsimp [q]; noncomm_ring [hp]
  have hpq : p*q=0 := by dsimp [q]; rw [mul_sub, mul_one, hp, sub_self]
  have hqp : q*p=0 := by dsimp [q]; rw [sub_mul, one_mul, hp, sub_self]
  have hpn : p*n=n := by dsimp [n]; simp only [←mul_assoc, hp]
  have hqn : q*n=0 := by dsimp [n]; simp only [←mul_assoc, hqp, zero_mul]
  have hnp : n*p=0 := by dsimp [n]; rw [mul_assoc _ q p, hqp, mul_zero]
  have hnq : n*q=n := by dsimp [n]; rw [mul_assoc _ q q, hq]
  have hnn : n*n=0 := by calc
    _ = n*(p*n) := by rw [hpn]
    _ = _ := by rw [←mul_assoc, hnp, zero_mul]
  have huu : u*u=1 := calc
    _ = p*p - p*q - q*p + q*q := by dsimp only [u]; noncomm_ring
    _ = _ := by rw [hp, hpq, hqp, hq, sub_zero, sub_zero, hsum]
  have hun : u*n=n := by dsimp [u]; rw [sub_mul, hpn, hqn, sub_zero]
  have hnu : n*u= -n := by dsimp [u]; rw [mul_sub, hnp, hnq, zero_sub]
  have he : u*(1+n)*u=1-n := by rw [mul_add, mul_one, hun, add_mul, huu, hnu, sub_eq_add_neg]
  have hv : (1+n)*(1-n)=1 := by rw [mul_sub, mul_one, add_mul, one_mul, hnn, add_zero]; abel
  let Δ := fugledeKadisonDeterminant τ
  have hdu : Δ u * Δ u = 1 := (determinant_mul τ u u).symm.trans ((congrArg Δ huu).trans (determinant_one_eq_one τ))
  have hconj : Δ (1-n) = Δ (1+n) := calc
    _ = Δ u * Δ (1+n) * Δ u := by dsimp [Δ]; rw [←he, determinant_mul, determinant_mul]
    _ = Δ u * Δ u * Δ (1+n) := by ac_rfl
    _ = _ := by rw [hdu, one_mul]
  have hpow : Δ (1+n) ^ 2 = 1 := calc
    _ = Δ (1+n) * Δ (1-n) := by rw [hconj, pow_two]
    _ = _ := (determinant_mul τ _ _).symm.trans ((congrArg Δ hv).trans (determinant_one_eq_one τ))
  apply (ENNReal.toReal_eq_one_iff _).mp
  apply (pow_eq_one_iff_of_nonneg ENNReal.toReal_nonneg (by norm_num : (2 : ℕ) ≠ 0)).mp
  simpa [ENNReal.toReal_pow] using congrArg ENNReal.toReal hpow

/-- Exact determinant splitting for arbitrary invariant idempotents, with
the complementary identity inserted into each diagonal corner. -/
theorem determinant_upperTriangular (τ : TracialState A) (p a : A)
    (hp : p*p=p) (hinv : (1-p)*a*p=0) :
    fugledeKadisonDeterminant τ a =
      fugledeKadisonDeterminant τ (p*a*p + (1-p)) *
        fugledeKadisonDeterminant τ (p+(1-p)*a*(1-p)) := by
  let q := 1-p
  let n := p*a*q
  let x := p*a*p
  let y := q*a*q
  have hsum : p+q=1 := by dsimp [q]; abel
  have hq : q*q=q := by dsimp [q]; noncomm_ring [hp]
  have hpq : p*q=0 := by dsimp [q]; rw [mul_sub, mul_one, hp, sub_self]
  have hqp : q*p=0 := by dsimp [q]; rw [sub_mul, one_mul, hp, sub_self]
  have hpn : p*n=n := by dsimp [n]; simp only [←mul_assoc, hp]
  have hnp : n*p=0 := by dsimp [n]; rw [mul_assoc _ q p, hqp, mul_zero]
  have hnq : n*q=n := by dsimp [n]; rw [mul_assoc _ q q, hq]
  have hpx : p*x=x := by dsimp [x]; simp only [←mul_assoc, hp]
  have hyp : y*p=0 := by dsimp [y]; rw [mul_assoc _ q p, hqp, mul_zero]
  have hyq : y*q=y := by dsimp [y]; rw [mul_assoc _ q q, hq]
  have hnx : n*x=0 := by dsimp [x]; simp only [←mul_assoc, hnp, zero_mul]
  have hyx : y*x=0 := by dsimp [x]; simp only [←mul_assoc, hyp, zero_mul]
  have hyn : y*n=0 := by dsimp [n]; simp only [←mul_assoc, hyp, zero_mul]
  have ha : a=x+n+y := calc
    _ = (p+q)*a*(p+q) := by rw [hsum, one_mul, mul_one]
    _ = _ := by simp only [add_mul, mul_add, show q*a*p=0 from hinv]; dsimp [x,y,n]; abel
  have hfact : (p+y)*(1+n)*(x+q) = a := by
    rw [ha]
    simp only [mul_add, add_mul, mul_one, hnq,hpn,hyn,hpx,hpq,hyx,hyq,hnx,
      add_zero,zero_add]
    abel
  change fugledeKadisonDeterminant τ a =
    fugledeKadisonDeterminant τ (x+q) * fugledeKadisonDeterminant τ (p+y)
  rw [←hfact, determinant_mul, determinant_mul, determinant_unipotent_corner τ p a hp, mul_one, mul_comm]

/-- Shifting by a scalar preserves triangularity at every spectral parameter. -/
theorem determinant_sub_scalar_upperTriangular (τ : TracialState A) (p a : A)
    (hp : p*p=p) (hinv : (1-p)*a*p=0) (z : ℂ) :
    let b := a - algebraMap ℂ A z
    fugledeKadisonDeterminant τ b =
      fugledeKadisonDeterminant τ (p*b*p+(1-p)) *
        fugledeKadisonDeterminant τ (p+(1-p)*b*(1-p)) := by
  apply determinant_upperTriangular τ _ _ hp
  have hqp : (1-p)*p=0 := by rw [sub_mul, one_mul, hp, sub_self]
  rw [mul_sub, sub_mul, hinv, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
    mul_one, smul_mul_assoc, hqp, smul_zero, sub_self]

end BishopOperators

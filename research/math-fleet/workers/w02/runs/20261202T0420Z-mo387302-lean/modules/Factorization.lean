import Whitening
import GaugeDefs

namespace MO387302

open Matrix Gauge

private theorem diag_tri_prod {n : ℕ} {X Y : M n} (hX : X.IsLowerTriangular)
    (hY : Y.IsLowerTriangular) (i : Fin n) : (X*Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [hY (show j < i from h),mul_zero]
    · rw [hX (show i < j from h),zero_mul]
  · simp

/-- Common diagonal triangular factors for the two transposed channels. -/
structure Factors {n : ℕ} (B T A : M n) where
  P : M n
  Q : M n
  d : Fin n → ℝ
  pu : IsUnit P
  qu : IsUnit Q
  du : IsUnit (diagonal d)
  pl : P.IsLowerTriangular
  ql : Q.IsLowerTriangular
  pd : ∀ i, P i i = 1
  qd : ∀ i, Q i i = 1
  plus : 1+A = P*(diagonal d*Q.transpose)
  minus : 1-A = Q*(diagonal d*P.transpose)
  ratio : Q*P⁻¹ = T*B*T⁻¹

theorem exists_factors {n : ℕ} (B T A : M n) (hB : B.IsLowerTriangular)
    (hBd : ∀ i, B i i = 1) (hT : T.IsLowerTriangular) (htu : IsUnit T)
    (hplus : 1+A=T*B.transpose*T.transpose) (hminus : 1-A=T*B*T.transpose) :
    Nonempty (Factors B T A) := by
  classical
  let d := fun i ↦ T i i ^ 2
  let r := fun i ↦ (T i i)⁻¹
  let R : M n := diagonal r
  have hdiag : ∀ i, T i i ≠ 0 := by
    have hh := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T).mp htu)
    rw [det_of_isLowerTriangular T hT, Finset.prod_ne_zero_iff] at hh
    exact fun i ↦ hh i (Finset.mem_univ i)
  have hbu : IsUnit B := by
    rw [isUnit_iff_isUnit_det,det_of_isLowerTriangular B hB]
    simp [hBd]
  have hru : IsUnit R := by
    rw [isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hdiag i)
  have hdu : IsUnit (diagonal d) := by
    rw [isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hdiag i)
  have hr : R.IsLowerTriangular := blockTriangular_diagonal r
  have hrT : R.transpose=R := diagonal_transpose _
  have hid : R * (diagonal d * R) = 1 := by
    rw [show R = diagonal r from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    simp [d,r,pow_two,hdiag]
  have pdiag (i : Fin n) : (T*R) i i = 1 := by
    rw [diag_tri_prod hT hr]
    simp [R,r,hdiag]
  let _ : Invertible R := hru.invertible
  refine ⟨⟨T*R,T*B*R,d,htu.mul hru,(htu.mul hbu).mul hru,hdu,
    hT.mul hr,(hT.mul hB).mul hr,pdiag,?_,?_,?_,?_⟩⟩
  · intro i
    rw [diag_tri_prod (hT.mul hB) hr,diag_tri_prod hT hB,hBd,mul_one]
    simp [R,r,hdiag]
  · rw [hplus, transpose_mul, transpose_mul, hrT]
    calc
      T*B.transpose*T.transpose = T*(1*(B.transpose*T.transpose)) := by simp [mul_assoc]
      _ = T*((R*(diagonal d*R))*(B.transpose*T.transpose)) := by rw [hid]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [hminus, transpose_mul, hrT]
    calc
      T*B*T.transpose = T*B*(1*T.transpose) := by simp
      _ = T*B*((R*(diagonal d*R))*T.transpose) := by rw [hid]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_inv_cancel_right_of_invertible]

end MO387302

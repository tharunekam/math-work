import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.Fin

namespace HankelCertificate

/-- A nonzero integer vector in the kernel certifies a zero determinant. -/
theorem det_eq_zero_of_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (v : ι → ℤ) (hv : v ≠ 0) (hAv : A.mulVec v = 0) :
    A.det = 0 := by
  by_contra hdet
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet hAv)

/-- The Hankel matrix of order `n`, beginning at the zero-based position `k`. -/
def hankel (a : ℕ → ℤ) (k n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => a (k + i.val + j.val)

/-- The certificate consists of one nonzero coefficient and the `n` row sums. -/
theorem hankel_det_eq_zero (a : ℕ → ℤ) (k n : ℕ) (v : Fin n → ℤ)
    (t : Fin n) (ht : v t ≠ 0)
    (hrows : ∀ i : Fin n, ∑ j : Fin n, a (k + i.val + j.val) * v j = 0) :
    (hankel a k n).det = 0 := by
  apply det_eq_zero_of_kernel _ v
  · intro hv
    exact ht (congrFun hv t)
  · exact funext hrows

/-- The three entries of the certificate vector are `1, -2, 1`. -/
private def secondDifference (j : Fin 3) : ℤ := if j.val = 1 then -2 else 1

/-- A smoke test for the arithmetic progression `a(m) = m+1`, with shift 4 and order 3. -/
theorem arithmetic_progression_control :
    (hankel (fun m => (m : ℤ) + 1) 4 3).det = 0 := by
  apply hankel_det_eq_zero _ _ _ secondDifference 0
  · decide
  · intro i
    rw [Fin.sum_univ_three]
    exact (by decide +revert)

end HankelCertificate

#print axioms HankelCertificate.det_eq_zero_of_kernel
#print axioms HankelCertificate.hankel_det_eq_zero
#print axioms HankelCertificate.arithmetic_progression_control

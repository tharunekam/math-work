import Mathlib.Analysis.Matrix.Normed
import Mathlib

namespace W9061591.WilsonGeometry

open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

theorem frobenius_sq_sum (A : Matrix m n ℂ) :
    ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

theorem frobenius_norm_sq_eq_trace (A : Matrix m n ℂ) :
    (‖A‖ : ℂ)^2 = (A * Aᴴ).trace := by
  classical
  rw [← Complex.ofReal_pow, frobenius_sq_sum]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem norm_apply_le_frobenius_norm (A : Matrix m n ℂ) (i : m) (j : n) :
    ‖A i j‖ ≤ ‖A‖ := by
  classical
  have row : ‖A i j‖^2 ≤ ∑ t, ‖A i t‖^2 :=
    Finset.single_le_sum (f := fun t => ‖A i t‖^2) (fun t _ => sq_nonneg _) (Finset.mem_univ j)
  have allrows : (∑ t, ‖A i t‖^2) ≤ ∑ k, ∑ t, ‖A k t‖^2 :=
    Finset.single_le_sum (f := fun k => ∑ t, ‖A k t‖^2)
      (fun k _ => Finset.sum_nonneg fun t _ => sq_nonneg _) (Finset.mem_univ i)
  have h := row.trans allrows
  rw [← frobenius_sq_sum] at h
  nlinarith [norm_nonneg (A i j), norm_nonneg A]

#print axioms frobenius_norm_sq_eq_trace
#print axioms norm_apply_le_frobenius_norm
end W9061591.WilsonGeometry

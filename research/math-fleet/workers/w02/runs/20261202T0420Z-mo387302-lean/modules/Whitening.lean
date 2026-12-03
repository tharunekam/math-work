import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

namespace MO387302

open Matrix

/-- A positive definite real matrix can be reduced to the identity by an
invertible lower triangular congruence, in the original coordinate order. -/
theorem exists_lower_whitening {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      T.IsLowerTriangular ∧ IsUnit T ∧ T * G * T.transpose = 1 := by
  classical
  let V := LDL.lowerInv hG
  let piv := LDL.diagEntries hG
  have hV : IsUnit V := isUnit_of_invertible V
  have hconj : diagonal piv = V * G * V.conjTranspose := LDL.diag_eq_lowerInv_conj hG
  have hpos : ∀ i, 0 < piv i :=
    posDef_diagonal_iff.mp (hconj ▸ hG.mul_mul_conjTranspose_same
      (vecMul_injective_of_isUnit hV))
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (piv i))⁻¹
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal d
  have hd : ∀ i, d i ≠ 0 := fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hpos i)).ne'
  have hD : IsUnit D := by
    rw [isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
  refine ⟨D * V, ?_, hD.mul hV, ?_⟩
  · intro i j hij
    simp only [D, diagonal_mul]
    exact mul_eq_zero_of_right _ (LDL.lowerInv_triangular hG hij)
  · have flip : V.transpose = V.conjTranspose := by ext; rfl
    rw [Matrix.transpose_mul, flip, show D.transpose = D from Matrix.diagonal_transpose _]
    calc
      D * V * G * (V.conjTranspose * D) = D * (V * G * V.conjTranspose) * D := by
        simp only [Matrix.mul_assoc]
      _ = D * diagonal piv * D := by rw [← hconj]
      _ = 1 := by
        rw [show D = diagonal d from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal,
          ← Matrix.diagonal_one]
        congr 1
        funext i
        dsimp [d]
        have h := Real.sq_sqrt (hpos i).le
        have hn := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp
        nlinarith

end MO387302

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

noncomputable section

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder

variable {ι : Type*}
abbrev Mat (α : Type*) := Matrix α α ℝ

def dup (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks A 0 0 A
def nextP (P : Mat ι) : Mat (ι ⊕ ι) :=
  (1/2 : ℝ) • fromBlocks P P P P
def nextT (P T : Mat ι) : Mat (ι ⊕ ι) := fromBlocks T 0 P T
def update (P : Mat ι) : Mat (ι ⊕ ι) :=
  (1/2 : ℝ) • fromBlocks P P (-P) (-P)
def nextD (P D : Mat ι) : Mat (ι ⊕ ι) := dup D + update P

theorem dup_add (A B : Mat ι) : dup (A+B) = dup A + dup B := by
  simp [dup,fromBlocks_add]
theorem dup_neg (A : Mat ι) : dup (-A) = -dup A := by simp [dup, fromBlocks_neg]
theorem dup_sub (A B : Mat ι) : dup (A-B) = dup A - dup B := by
  simp [sub_eq_add_neg, dup_add,dup_neg]
theorem dup_one [DecidableEq ι] : dup (1 : Mat ι) = 1 := fromBlocks_one
theorem dup_smul (r : ℝ) (A : Mat ι) : dup (r • A) = r • dup A := by
  simp [dup, fromBlocks_smul]
theorem dup_mul [Fintype ι] (A B : Mat ι) : dup (A*B) = dup A * dup B := by
  simp [dup,fromBlocks_multiply]
theorem dup_transpose (A : Mat ι) : (dup A).transpose = dup A.transpose := by
  simp [dup, fromBlocks_transpose]

theorem dup_nonneg [Fintype ι] [DecidableEq ι] {A : Mat ι} (h : 0 ≤ A) : 0 ≤ dup A := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  have hf (Y : Mat ι) : star Y = Y.transpose := by ext; rfl
  have hf' (Y : Mat (ι ⊕ ι)) : star Y = Y.transpose := by ext; rfl
  rw [hX, hf, dup_mul, ← dup_transpose, ← hf']
  exact star_mul_self_nonneg _

theorem dup_mono [Fintype ι] [DecidableEq ι] {A B : Mat ι} (h : A ≤ B) : dup A ≤ dup B := by
  rw [← sub_nonneg, ← dup_sub]
  exact dup_nonneg (sub_nonneg.mpr h)

theorem nextP_symm {P : Mat ι} (hP : P.transpose = P) :
    (nextP P).transpose = nextP P := by
  simp [nextP, fromBlocks_transpose, hP]

theorem nextP_idem [Fintype ι] {P : Mat ι} (hP : P * P = P) :
    nextP P * nextP P = nextP P := by
  simp only [nextP, Matrix.smul_mul, Matrix.mul_smul, fromBlocks_multiply, hP,
    fromBlocks_smul]
  congr 1 <;> module

theorem nextP_mul_D [Fintype ι] {P D : Mat ι} (hD : P * D = 0) :
    nextP P * nextD P D = 0 := by
  simp only [nextD, mul_add, nextP, dup, update, Matrix.smul_mul, Matrix.mul_smul,
    fromBlocks_multiply, hD, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    add_neg_cancel, fromBlocks_zero, smul_zero]

theorem gram_update [Fintype ι] {P : Mat ι} (hS : P.transpose = P) (hP : P * P = P) :
    (update P).transpose * update P = nextP P := by
  simp only [update, nextP, transpose_smul, fromBlocks_transpose, transpose_neg, hS,
    Matrix.smul_mul, Matrix.mul_smul, fromBlocks_multiply, hP, neg_mul_neg, fromBlocks_smul]
  congr 1 <;> module

theorem gram_step [Fintype ι] {P D : Mat ι} (hS : P.transpose = P) (hP : P * P = P)
    (hD : P*D = 0) : (nextD P D).transpose * nextD P D =
      dup (D.transpose * D) + nextP P := by
  have hD' : D.transpose * P = 0 := by
    simpa [transpose_mul,hS] using congrArg Matrix.transpose hD
  have hx : (dup D).transpose * update P = 0 := by
    simp [dup, update, fromBlocks_multiply, fromBlocks_transpose, hD']
  have hy : (update P).transpose * dup D = 0 := by
    simpa [transpose_mul] using congrArg Matrix.transpose hx
  rw [nextD, transpose_add, add_mul, mul_add, mul_add, hx, hy, add_zero, zero_add,
    gram_update hS hP, dup_transpose, ← dup_mul]

theorem skew_step {P T D : Mat ι} (hS : P.transpose = P)
    (h : T - T.transpose = D.transpose - D) :
    nextT P T - (nextT P T).transpose = (nextD P D).transpose - nextD P D := by
  simp only [nextT, nextD, dup, update, transpose_add, transpose_smul,
    fromBlocks_transpose, transpose_zero, transpose_neg, hS, fromBlocks_smul,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, zero_add]
  have hh : T + -T.transpose = D.transpose + -D := h
  congr 1 <;> first | (linear_combination (norm := module) hh) | module

theorem symm_step [DecidableEq ι] {P T : Mat ι} (hS : P.transpose = P) :
    nextT P T + (nextT P T).transpose + 1 - nextP P =
      dup (T + T.transpose + 1 - P) + nextP P := by
  rw [← dup_one]
  simp only [nextT, nextP, dup, fromBlocks_transpose, hS, transpose_zero,
    fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    zero_add, add_zero]
  congr 1 <;> module

theorem eigen_step [Fintype ι] {P T : Mat ι} (a : ℝ) (hS : P.transpose = P) (hP : P*P = P)
    (hT : (T+T.transpose)*P = a • P) :
    (nextT P T + (nextT P T).transpose) * nextP P = (a+1) • nextP P := by
  simp only [nextT, nextP, fromBlocks_transpose, hS, transpose_zero, fromBlocks_add,
    zero_add, add_zero, Matrix.mul_smul, fromBlocks_multiply, hP, hT, fromBlocks_smul]
  congr 1 <;> module

end MO387302.Dyadic

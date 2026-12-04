import Mathlib

namespace ShallitHankelCofactor

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def RightKernelConstant (A : Matrix ι ι R) : Prop :=
  ∀ v : ι → R, A.mulVec v = 0 → ∀ i j, v i = v j

def LeftKernelConstant (A : Matrix ι ι R) : Prop :=
  ∀ v : ι → R, Matrix.vecMul v A = 0 → ∀ i j, v i = v j

theorem entries_equal_of_products_zero (A B : Matrix ι ι R)
    (hAB : A * B = 0) (hBA : B * A = 0)
    (hr : RightKernelConstant A) (hl : LeftKernelConstant A)
    (i j r c : ι) : B i j = B r c := by
  have col (y : ι) : A.mulVec (fun x => B x y) = 0 := by
    funext x
    exact congrArg (fun M : Matrix ι ι R => M x y) hAB
  have row (x : ι) : Matrix.vecMul (fun y => B x y) A = 0 := by
    funext y
    exact congrArg (fun M : Matrix ι ι R => M x y) hBA
  exact (hr _ (col j) i r).trans (hl _ (row r) j c)

theorem adjugate_entries_equal (A : Matrix ι ι R) (hd : A.det = 0)
    (hr : RightKernelConstant A) (hl : LeftKernelConstant A)
    (i j r c : ι) : A.adjugate i j = A.adjugate r c :=
  entries_equal_of_products_zero A A.adjugate
    (by rw [Matrix.mul_adjugate, hd, zero_smul])
    (by rw [Matrix.adjugate_mul, hd, zero_smul]) hr hl i j r c

theorem adjugate_entry_ne_zero (A : Matrix ι ι R) (hd : A.det = 0)
    (hr : RightKernelConstant A) (hl : LeftKernelConstant A) (ha : A.adjugate ≠ 0)
    (i j : ι) : A.adjugate i j ≠ 0 := by
  intro hij
  apply ha
  ext r c
  exact (adjugate_entries_equal A hd hr hl r c i j).trans hij

theorem complementary_minor_ne_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hd : A.det = 0) (hr : RightKernelConstant A) (hl : LeftKernelConstant A)
    (ha : A.adjugate ≠ 0) (i j : Fin (n+1)) :
    (A.submatrix i.succAbove j.succAbove).det ≠ 0 := by
  intro h
  apply adjugate_entry_ne_zero A hd hr hl ha j i
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, h, mul_zero]

#print axioms entries_equal_of_products_zero
#print axioms adjugate_entries_equal
#print axioms adjugate_entry_ne_zero
#print axioms complementary_minor_ne_zero

end ShallitHankelCofactor

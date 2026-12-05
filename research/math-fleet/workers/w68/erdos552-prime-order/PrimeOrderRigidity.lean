import Mathlib

namespace W68PrimeOrder

/-- An intertwiner from an invertible operator to a nilpotent operator is zero. -/
theorem nilpotent_unit_intertwiner {R : Type*} [MonoidWithZero R] {N U X : R}
    (nilpotent : IsNilpotent N) (invertible : IsUnit U) (relation : N * X = X * U) :
    X = 0 := by
  obtain ⟨m, vanishes⟩ := nilpotent
  have powers : X * U^m = N^m * X := (show SemiconjBy X U N from relation.symm).pow_right m
  apply (invertible.pow m).mul_right_cancel
  simpa [vanishes] using powers

/-- Square roots whose differences from one central scalar are nilpotent
coincide whenever twice the scalar is invertible. -/
theorem squareRootUnique {R : Type*} [Ring R] (A B c : R)
    (centralA : Commute c A) (centralB : Commute c B)
    (square : A*A = B*B) (nilA : IsNilpotent (A-c)) (nilB : IsNilpotent (B-c))
    (twice : IsUnit (c+c)) : A = B := by
  have central : Commute (B-c) (c+c) :=
    (centralB.symm.sub_left (Commute.refl c)).add_right
      (centralB.symm.sub_left (Commute.refl c))
  have unit_sum := nilB.isUnit_add_right_of_commute twice central
  have unit : IsUnit (-(B+c)) := by
    rw [show B+c = (B-c)+(c+c) by abel]
    exact unit_sum.neg
  apply sub_eq_zero.mp
  apply nilpotent_unit_intertwiner nilA unit
  simp only [sub_mul, mul_sub, mul_neg, mul_add]
  rw [square, centralA.eq, centralB.eq]
  abel

/-- The field-valued matrix version applies to the two modular adjacency matrices. -/
theorem matrixSquareRootUnique {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι F) (k : F) (twice : k+k ≠ 0)
    (square : A*A = B*B)
    (nilA : IsNilpotent (A-algebraMap F (Matrix ι ι F) k))
    (nilB : IsNilpotent (B-algebraMap F (Matrix ι ι F) k)) : A = B := by
  apply squareRootUnique A B (algebraMap F (Matrix ι ι F) k)
      (Algebra.commute_algebraMap_left _ _) (Algebra.commute_algebraMap_left _ _) square nilA nilB
  rw [← map_add]
  exact (isUnit_iff_ne_zero.mpr twice).map _

end W68PrimeOrder

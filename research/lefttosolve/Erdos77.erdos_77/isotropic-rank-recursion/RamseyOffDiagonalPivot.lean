import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace RamseyOffDiagonal

/-- After removing the row and column vertices of a maximum disjoint
nonsingular pivot, the remaining off-diagonal entries have a completion
with rank at most the pivot size. The statement applies to nonsymmetric
matrices and arbitrary fields. -/
theorem outside_pivot_completion {F S V X : Type*} [Field F] [Fintype S] [DecidableEq S]
    [Fintype X] (A : Matrix V V F) (rows cols : S → V) (outside : X → V)
    (separate : ∀ i j, rows i ≠ cols j)
    (offRows : ∀ x i, outside x ≠ rows i) (offCols : ∀ x j, outside x ≠ cols j)
    (distinct : Function.Injective outside) (good : (A.submatrix rows cols).det ≠ 0)
    (maximal : ∀ r c : S ⊕ Unit → V, (∀ i j, r i ≠ c j) →
      (A.submatrix r c).rank ≤ Fintype.card S) :
    ∃ M : Matrix X X F, M.rank ≤ Fintype.card S ∧
      ∀ x y, x ≠ y → M x y = A (outside x) (outside y) := by
  classical
  let P := A.submatrix rows cols
  let L := A.submatrix outside cols
  let R := A.submatrix rows outside
  have pu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr good)
  let : Invertible P := pu.invertible
  refine ⟨L * ⅟P * R,(Matrix.rank_mul_le_right _ _).trans R.rank_le_card_height,?_⟩
  intro x y hxy
  let r : S ⊕ Unit → V := Sum.elim rows (fun _ => outside x)
  let c : S ⊕ Unit → V := Sum.elim cols (fun _ => outside y)
  have disjoint (i j : S ⊕ Unit) : r i ≠ c j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact separate i j
      | inr _ => exact (offRows y i).symm
    | inr _ =>
      cases j with
      | inl j => exact offCols x j
      | inr _ => exact fun h => hxy (distinct h)
  have singular : (A.submatrix r c).det = 0 := by
    by_contra nz
    have cap := maximal r c disjoint
    rw [Matrix.rank_of_det_ne_zero nz] at cap
    simp at cap
  let B : Matrix S Unit F := fun i _ => A (rows i) (outside y)
  let C : Matrix Unit S F := fun _ j => A (outside x) (cols j)
  let D : Matrix Unit Unit F := fun _ _ => A (outside x) (outside y)
  have border : A.submatrix r c = Matrix.fromBlocks P B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [border, Matrix.det_fromBlocks₁₁] at singular
  have residual := (mul_eq_zero.mp singular).resolve_left good
  rw [Matrix.det_unique] at residual
  exact (sub_eq_zero.mp residual).symm

end RamseyOffDiagonal

#print axioms RamseyOffDiagonal.outside_pivot_completion

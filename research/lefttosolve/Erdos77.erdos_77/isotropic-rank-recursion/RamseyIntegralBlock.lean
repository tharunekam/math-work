import Mathlib.LinearAlgebra.Matrix.Rank

namespace RamseyEditBarrier

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- An integral right inverse certifies the full row rank of the same
rectangular block after base change to every field. -/
theorem rank_of_integral_right_inverse (F : Type*) [Field F]
    (C : Matrix I J ℤ) (D : Matrix J I ℤ) (witness : C * D = 1) :
    (C.map (Int.castRingHom F)).rank = Fintype.card I := by
  classical
  let f := Int.castRingHom F
  have prod : C.map f * D.map f = 1 := by
    calc
      _ = (C*D).map f := Matrix.map_mul.symm
      _ = (1 : Matrix I I ℤ).map f := congrArg (fun T : Matrix I I ℤ => T.map f) witness
      _ = 1 := map_one f.mapMatrix
  apply Nat.le_antisymm (C.map f).rank_le_card_height
  calc
    Fintype.card I = (1 : Matrix I I F).rank := Matrix.rank_one.symm
    _ = (C.map f * D.map f).rank := congrArg Matrix.rank prod.symm
    _ ≤ _ := Matrix.rank_mul_le_left _ _

/-- A fitting matrix containing the given rectangle has the same rank
lower bound, regardless of every entry outside that rectangle. -/
theorem rank_of_certified_block {V F : Type*} [Fintype V] [Field F]
    (C : Matrix I J ℤ) (D : Matrix J I ℤ) (witness : C * D = 1)
    (M : Matrix V V F) (i : I → V) (j : J → V)
    (same : ∀ a b, M (i a) (j b) = (C a b : F)) : Fintype.card I ≤ M.rank := by
  have block : M.submatrix i j = C.map (Int.castRingHom F) := by
    ext a b
    exact same a b
  rw [← rank_of_integral_right_inverse F C D witness,← block]
  exact M.rank_submatrix_le i j

end RamseyEditBarrier

#print axioms RamseyEditBarrier.rank_of_integral_right_inverse
#print axioms RamseyEditBarrier.rank_of_certified_block

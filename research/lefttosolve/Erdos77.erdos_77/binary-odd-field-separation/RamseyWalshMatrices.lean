import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RamseyWalshMatrices

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

omit [Fintype I] in
/-- Matrix rank subadditivity on finite rectangular cuts. -/
theorem rank_sum_le (A B : Matrix I J F) : (A+B).rank ≤ A.rank+B.rank := by
  classical
  let U := LinearMap.range A.mulVecLin
  let V := LinearMap.range B.mulVecLin
  have inclusion : LinearMap.range (A+B).mulVecLin ≤ U ⊔ V := by
    rintro z ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono inclusion).trans (Submodule.finrank_add_le_finrank_add_finrank U V)

/-- Expressing the constant term through one coordinate and the adjacency
term by left multiplication costs at most one rank. -/
theorem rank_affine_cut (l : Matrix I Unit F) (r : Matrix Unit J F)
    (D : Matrix I I F) (A : Matrix I J F) : (l*r+D*A).rank ≤ 1+A.rank := by
  have hl : l.rank ≤ 1 := by simpa using l.rank_le_card_width
  exact (rank_sum_le _ _).trans
    (Nat.add_le_add ((Matrix.rank_mul_le_left l r).trans hl) (Matrix.rank_mul_le_right D A))

/-- A scalar sign transform on a cut reads one minus twice the fitted entry.
An arbitrary fitting matrix on a larger vertex set bounds the cut rank. -/
theorem signed_cut_rank_le {K : Type*} [Fintype K] (M : Matrix K K F)
    (rows : I → K) (cols : J → K) :
    (Matrix.of (fun i j => 1 - 2 * M (rows i) (cols j))).rank ≤ 1+M.rank := by
  classical
  let l : Matrix I Unit F := Matrix.of (fun _ _ => 1)
  let r : Matrix Unit J F := Matrix.of (fun _ _ => 1)
  let A := M.submatrix rows cols
  let D : Matrix I I F := Matrix.diagonal (fun _ => -2)
  have heq : Matrix.of (fun i j => 1 - 2 * M (rows i) (cols j)) = l*r+D*A := by
    ext i j
    simp [l, r, D, A, Matrix.mul_apply, Matrix.diagonal, sub_eq_add_neg]
  rw [heq]
  exact (rank_affine_cut l r D A).trans (Nat.add_le_add_left (M.rank_submatrix_le rows cols) 1)

end RamseyWalshMatrices

#print axioms RamseyWalshMatrices.rank_sum_le
#print axioms RamseyWalshMatrices.rank_affine_cut
#print axioms RamseyWalshMatrices.signed_cut_rank_le

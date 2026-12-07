module
public import RamseyMatrixCoordinateFactors
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

public section

namespace Erdos77BinaryDiagonal

open scoped Kronecker

/-- A pointwise product of two matrix factorizations factors through the product index. -/
theorem pointwise_rank_cap {V I J K : Type} [Fintype V] [Fintype I] [Fintype J] [Field K]
    (A : Matrix V I K) (B : Matrix I V K) (C : Matrix V J K) (D : Matrix J V K) :
    (Matrix.of fun x y => (A*B) x y*(C*D) x y).rank ≤ Fintype.card I*Fintype.card J := by
  classical
  let dup (x : V) : V×V := (x,x)
  have form : (Matrix.of fun x y => (A*B) x y*(C*D) x y) =
      ((A ⊗ₖ C)*(B ⊗ₖ D)).submatrix dup dup := by
    rw [← Matrix.mul_kronecker_mul]
    rfl
  rw [form]
  calc
    _ ≤ ((A ⊗ₖ C)*(B ⊗ₖ D)).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ (A ⊗ₖ C).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (I×J) := Matrix.rank_le_card_width _
    _ = _ := Fintype.card_prod I J

/-- Rank controls how many diagonal entries of an off-diagonal Boolean matrix
can lie outside {0,1}, over an arbitrary field. -/
theorem exceptional_diagonal {V K : Type} [Fintype V] [Field K] [DecidableEq K]
    (M : Matrix V V K) (bits : ∀ x y,x≠y → M x y=0 ∨ M x y=1) :
    Fintype.card {x : V // M x x≠0 ∧ M x x≠1} ≤ M.rank*(M.rank+1) := by
  classical
  obtain ⟨F,G,coord⟩ := Erdos77MatrixPivots.rank_coordinates M
  let A : Matrix V (Fin M.rank) K := Matrix.of F
  let B : Matrix (Fin M.rank) V K := Matrix.of G
  let C : Matrix V (Option (Fin M.rank)) K :=
    Matrix.of fun x u => u.elim 1 (fun i => -F x i)
  let D : Matrix (Option (Fin M.rank)) V K :=
    Matrix.of fun u y => u.elim 1 (fun i => G i y)
  have onepart (x y : V) : (A*B) x y=M x y := by
    simpa only [A,B,Matrix.mul_apply,Matrix.of_apply] using (coord x y).symm
  have otherpart (x y : V) : (C*D) x y=1-M x y := by
    rw [coord x y]
    simp only [C,D,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_option,Option.elim_none,
      Option.elim_some,one_mul,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  let v (x : V) := M x x*(1-M x x)
  have form : (Matrix.of fun x y => (A*B) x y*(C*D) x y) = Matrix.diagonal v := by
    ext x y
    rw [Matrix.of_apply,onepart,otherpart]
    by_cases h : x=y
    · subst y
      exact (Matrix.diagonal_apply_eq v x).symm
    · rw [Matrix.diagonal_apply_ne v h]
      rcases bits x y h with z | o
      · rw [z,zero_mul]
      · rw [o,sub_self,mul_zero]
  have rank := pointwise_rank_cap A B C D
  rw [form,Matrix.rank_diagonal] at rank
  have e : {x : V // M x x≠0 ∧ M x x≠1} ≃ {x : V // v x≠0} :=
    Equiv.subtypeEquivRight (fun x => by
      simp only [v,mul_ne_zero_iff,sub_ne_zero,ne_comm (a := (1:K))])
  calc
    _ = Fintype.card {x : V // v x≠0} := Fintype.card_congr e
    _ ≤ _ := by simpa only [Fintype.card_fin,Fintype.card_option] using rank

end Erdos77BinaryDiagonal

#print axioms Erdos77BinaryDiagonal.pointwise_rank_cap
#print axioms Erdos77BinaryDiagonal.exceptional_diagonal

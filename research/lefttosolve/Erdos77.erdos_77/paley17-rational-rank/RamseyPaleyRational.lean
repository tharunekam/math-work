import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

namespace Erdos77PaleyRational

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def adjacency (i j : Fin 17) : ℚ :=
  if ([1,2,4,8,9,13,15,16] : List ℕ).contains ((j.val+17-i.val)%17) then 1 else 0

def diagonal (i : Fin 17) : ℚ :=
  (((#[-2,-4,-2,0,-4,0,0,0,-2,-2,0,0,0,-4,0,-2,-4] : Array ℤ).getD i.val 0 : ℤ) : ℚ)

def witness : Matrix (Fin 17) (Fin 17) ℚ :=
  fun i j => if i=j then diagonal i else adjacency i j

theorem prescribed_pair {i j : Fin 17} (h : i ≠ j) : witness i j = adjacency i j := by
  simp [witness, h]

def first (i : Fin 13) : Fin 17 := ⟨i.val, by omega⟩
def columns : Matrix (Fin 17) (Fin 13) ℚ := fun i j => witness i (first j)
def coefficients : Matrix (Fin 13) (Fin 17) ℚ := fun i j =>
  (((#[2,0,0,0,0,0,0,0,0,0,0,0,0,-4,4,-2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-2,2,-1,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,4,-4,4,0,0,0,2,0,0,0,0,0,0,0,0,0,2,2,-2,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,-1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,-2,0,1,2,0,0,0,0,0,0,2,0,0,0,0,0,0,4,0,-1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,-4,3,-4,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,-4,0,0,0,0,0,0,0,0,0,2,0,0,0,-4,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,-2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,2,-2,2,-4] : Array ℤ).getD (i.val*17+j.val) 0 : ℤ) : ℚ) / 2

private def table {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem table_sound {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) (h : table A B = true) : A = B := by
  unfold table at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

theorem factorization : witness = columns * coefficients := by
  exact table_sound _ _ (by decide +kernel)

def pivot : Matrix (Fin 13) (Fin 13) ℚ := witness.submatrix first first
def pivotInverse : Matrix (Fin 13) (Fin 13) ℚ := fun i j =>
  (((#[-16,-10,-8,0,2,-2,14,6,4,-12,-2,-4,16,-10,-11,-8,0,3,-3,11,7,6,-10,-5,-4,16,-8,-8,-12,0,4,0,8,4,8,-8,-4,-8,20,0,0,0,4,4,4,0,-4,0,-4,-4,-4,8,2,3,4,4,1,3,1,-7,-2,-2,1,-4,0,-2,-3,0,4,3,-3,7,3,2,-6,-5,-4,4,14,11,8,0,1,7,-11,-11,-2,10,5,-4,-12,6,7,4,-4,-7,3,-11,1,-6,14,5,12,-20,4,6,8,0,-2,2,-2,-6,-8,4,6,4,-12,-12,-10,-8,-4,-2,-6,10,14,4,-8,-2,4,8,-2,-5,-4,-4,1,-5,5,5,6,-2,-3,0,8,-4,-4,-8,-4,-4,-4,-4,12,4,4,0,4,4,16,16,20,8,0,4,-12,-20,-12,8,8,4,-24] : Array ℤ).getD (i.val*13+j.val) 0 : ℤ) : ℚ) / 8

theorem pivot_right_inverse : pivot * pivotInverse = 1 := by
  exact table_sound _ _ (by decide +kernel)

theorem rank_witness : witness.rank = 13 := by
  apply Nat.le_antisymm
  · rw [factorization]
    exact (Matrix.rank_mul_le_left columns coefficients).trans columns.rank_le_width
  · have bound := Matrix.rank_mul_le_left pivot pivotInverse
    rw [pivot_right_inverse, Matrix.rank_one, Fintype.card_fin] at bound
    exact bound.trans (Matrix.rank_submatrix_le witness first first)

theorem exists_rational_rank_thirteen :
    ∃ M : Matrix (Fin 17) (Fin 17) ℚ,
      (∀ i j : Fin 17, i ≠ j → M i j = adjacency i j) ∧ M.rank = 13 :=
  ⟨witness, fun _ _ h => prescribed_pair h, rank_witness⟩

end Erdos77PaleyRational

#print axioms Erdos77PaleyRational.prescribed_pair
#print axioms Erdos77PaleyRational.factorization
#print axioms Erdos77PaleyRational.pivot_right_inverse
#print axioms Erdos77PaleyRational.rank_witness
#print axioms Erdos77PaleyRational.exists_rational_rank_thirteen

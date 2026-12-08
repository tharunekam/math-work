import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos77PaleyFieldTower

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩

abbrev F := ZMod 11

def adjacency (i j : Fin 17) : F :=
  if ([1, 2, 4, 8, 9, 13, 15, 16] : List ℕ).contains ((j.val + 17 - i.val) % 17) then 1 else 0

def witness : Matrix (Fin 17) (Fin 17) F := fun i j =>
  if i = j then ((#[5,5,4,7,4,4,0,7,7,7,7,0,4,4,7,4,5] : Array ℕ).getD i.val 0 : ℕ) else adjacency i j

def rowPrefix (i : Fin 12) : Fin 17 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

def columns : Matrix (Fin 17) (Fin 12) F := fun i j => witness i (rowPrefix j)

def coefficients : Matrix (Fin 12) (Fin 17) F := fun i j =>
  ((#[1,0,0,0,0,0,0,0,0,0,0,0,4,6,1,7,4,0,1,0,0,0,0,0,0,0,0,0,0,7,8,7,4,7,0,0,1,0,0,0,0,0,0,0,0,0,10,4,7,0,9,0,0,0,1,0,0,0,0,0,0,0,0,6,6,0,5,7,0,0,0,0,1,0,0,0,0,0,0,0,1,4,7,10,6,0,0,0,0,0,1,0,0,0,0,0,0,10,9,3,0,4,0,0,0,0,0,0,1,0,0,0,0,0,0,3,6,2,7,0,0,0,0,0,0,0,1,0,0,0,0,6,1,5,6,9,0,0,0,0,0,0,0,0,1,0,0,0,0,1,10,1,0,0,0,0,0,0,0,0,0,0,1,0,0,6,9,8,6,3,0,0,0,0,0,0,0,0,0,0,1,0,6,3,2,6,5,0,0,0,0,0,0,0,0,0,0,0,1,2,9,4,0,5] : Array ℕ).getD (17*i.val+j.val) 0 : ℕ)

def pivotInverse : Matrix (Fin 12) (Fin 17) F := fun i j =>
  ((#[1,1,2,8,1,10,8,5,0,3,4,2,1,7,8,8,10,10,9,1,1,2,3,7,2,8,0,1,0,6,8,4,5,10,7,8,8,8,1,4,7,3,9,7,2,8,2,2,1,10,0,7,1,5,8,1,9,8,6,0,10,10,6,3,5,3,7,8,6,0,5,2,8,9,8,9,8,7,4,5,9,3,8,10,5,1,4,7,1,8,5,7,0,2,2,7,0,1,5,2,9,6,9,0,8,10,5,9,3,2,10,8,8,0,3,2,10,10,3,10,4,3,7,2,6,5,8,2,5,3,8,7,2,7,8,2,0,2,10,7,9,10,7,6] : Array ℕ).getD (12*i.val+j.val) 0 : ℕ) *
    if j.val < 12 then 1 else 0

def selectColumns : Matrix (Fin 17) (Fin 12) F := fun i j => if i = rowPrefix j then 1 else 0

private def table {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem table_sound {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) (h : table A B = true) : A = B := by
  unfold table at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

theorem factor : witness = columns * coefficients := by
  exact table_sound _ _ (by decide +kernel)

theorem pivot : (pivotInverse * witness) * selectColumns = 1 := by
  exact table_sound _ _ (by decide +kernel)

theorem witness_rank : witness.rank = 12 := by
  apply Nat.le_antisymm
  · rw [factor]
    exact (Matrix.rank_mul_le_left _ _).trans columns.rank_le_width
  · have h := (Matrix.rank_mul_le_left (pivotInverse * witness) selectColumns).trans
        (Matrix.rank_mul_le_right pivotInverse witness)
    rw [pivot, Matrix.rank_one, Fintype.card_fin] at h
    exact h

theorem prescribed_off_diagonal (i j : Fin 17) (h : i ≠ j) : witness i j = adjacency i j := by
  simp [witness, h]

/-- The tangent obstruction at this fit takes every residue at a smooth vector. -/
theorem smooth_quadratic_values (r : F) : ∃ x y z : F,
    6*(10*x*x+y*y+2*z*z+20*x*y+18*x*z+4*y*z) = r ∧
    (10*x+10*y+9*z ≠ 0 ∨ 10*x+y+2*z ≠ 0 ∨ 9*x+2*y+2*z ≠ 0) := by
  exact (by decide +kernel : ∀ r : F, ∃ x y z : F,
    6*(10*x*x+y*y+2*z*z+20*x*y+18*x*z+4*y*z) = r ∧
    (10*x+10*y+9*z ≠ 0 ∨ 10*x+y+2*z ≠ 0 ∨ 9*x+2*y+2*z ≠ 0)) r

end Erdos77PaleyFieldTower

#print axioms Erdos77PaleyFieldTower.factor
#print axioms Erdos77PaleyFieldTower.pivot
#print axioms Erdos77PaleyFieldTower.witness_rank
#print axioms Erdos77PaleyFieldTower.prescribed_off_diagonal
#print axioms Erdos77PaleyFieldTower.smooth_quadratic_values

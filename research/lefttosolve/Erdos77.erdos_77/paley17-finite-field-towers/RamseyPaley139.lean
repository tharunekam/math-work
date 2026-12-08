import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos77Paley139

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 139) := ⟨by decide +kernel⟩

abbrev F := ZMod 139

def adjacency (i j : Fin 17) : F :=
  if ([1, 2, 4, 8, 9, 13, 15, 16] : List ℕ).contains ((j.val + 17 - i.val) % 17) then 1 else 0

def witness : Matrix (Fin 17) (Fin 17) F := fun i j =>
  if i = j then ((#[132, 0, 34, 6, 10, 134, 37, 115, 65, 65, 115, 37, 134, 10, 6, 34, 0] : Array ℕ).getD i.val 0 : ℕ)
  else adjacency i j

def rowPrefix (i : Fin 12) : Fin 17 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

def columns : Matrix (Fin 17) (Fin 12) F := fun i j => witness i (rowPrefix j)

def coefficients : Matrix (Fin 12) (Fin 17) F := fun i j =>
  ((#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 30, 138, 18, 17,
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 8, 135, 96, 82,
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81, 61, 61, 54, 40,
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 116, 138, 41, 3, 95,
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 35, 136, 83, 81, 74,
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 103, 130, 79, 73, 87,
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 111, 100, 128, 6, 101,
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 109, 113, 130, 14, 52,
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 67, 128, 113, 9, 32,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 25, 17, 18, 26, 31,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 85, 41, 81, 104, 9,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 109, 114, 100, 81, 69] : Array ℕ).getD (i.val * 17 + j.val) 0 : ℕ)

def pivot : Matrix (Fin 12) (Fin 12) F := witness.submatrix rowPrefix rowPrefix

def pivotInverse : Matrix (Fin 12) (Fin 12) F := fun i j =>
  ((#[0, 126, 47, 39, 95, 106, 23, 44, 86, 64, 22, 43,
     126, 103, 125, 114, 121, 137, 42, 103, 53, 63, 131, 117,
     47, 125, 79, 117, 10, 58, 68, 81, 87, 28, 88, 57,
     39, 114, 117, 23, 73, 128, 138, 121, 76, 32, 78, 5,
     95, 121, 10, 73, 0, 122, 111, 56, 7, 110, 7, 87,
     106, 137, 58, 128, 122, 53, 74, 104, 29, 118, 93, 9,
     23, 42, 68, 138, 111, 74, 65, 125, 51, 28, 86, 3,
     44, 103, 81, 121, 56, 104, 125, 124, 77, 130, 76, 57,
     86, 53, 87, 76, 7, 29, 51, 77, 18, 20, 119, 125,
     64, 63, 28, 32, 110, 118, 28, 130, 20, 88, 87, 54,
     22, 131, 88, 78, 7, 93, 86, 76, 119, 87, 49, 110,
     43, 117, 57, 5, 87, 9, 3, 57, 125, 54, 110, 60] : Array ℕ).getD (i.val * 12 + j.val) 0 : ℕ)

private def table {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem table_sound {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) (h : table A B = true) : A = B := by
  unfold table at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

theorem prescribed_off_diagonal (i j : Fin 17) (h : i ≠ j) : witness i j = adjacency i j := by
  simp [witness, h]

theorem factorization : witness = columns * coefficients :=
  table_sound _ _ (by decide +kernel)

theorem pivot_right_inverse : pivot * pivotInverse = 1 :=
  table_sound _ _ (by decide +kernel)

theorem witness_rank : witness.rank = 12 := by
  apply Nat.le_antisymm
  · rw [factorization]
    exact (Matrix.rank_mul_le_left columns coefficients).trans columns.rank_le_width
  · have h := Matrix.rank_mul_le_left pivot pivotInverse
    rw [pivot_right_inverse, Matrix.rank_one, Fintype.card_fin] at h
    exact h.trans (Matrix.rank_submatrix_le witness rowPrefix rowPrefix)

theorem no_spectral_root (x : F) : x ^ 2 - x - 4 ≠ 0 :=
  (by decide +kernel : ∀ y : ZMod 139, y ^ 2 - y - 4 ≠ 0) x

theorem no_quadratic_base_root (x : ZMod 13) : x ^ 2 ≠ 5 :=
  (by decide +kernel : ∀ y : ZMod 13, y ^ 2 ≠ 5) x

theorem quartic_has_no_root (x : ZMod 7) : x ^ 4 + x ^ 3 + 3*x ^ 2 + 6*x + 5 ≠ 0 :=
  (by decide +kernel : ∀ y : ZMod 7, y ^ 4 + y ^ 3 + 3*y ^ 2 + 6*y + 5 ≠ 0) x

theorem quartic_has_no_monic_quadratic_factors (a b c d : ZMod 7) :
    ¬ (a+c=1 ∧ b+a*c+d=3 ∧ a*d+b*c=6 ∧ b*d=5) :=
  (by decide +kernel : ∀ a b c d : ZMod 7,
    ¬ (a+c=1 ∧ b+a*c+d=3 ∧ a*d+b*c=6 ∧ b*d=5)) a b c d

end Erdos77Paley139

#print axioms Erdos77Paley139.prescribed_off_diagonal
#print axioms Erdos77Paley139.factorization
#print axioms Erdos77Paley139.pivot_right_inverse
#print axioms Erdos77Paley139.witness_rank
#print axioms Erdos77Paley139.no_spectral_root

#print axioms Erdos77Paley139.no_quadratic_base_root
#print axioms Erdos77Paley139.quartic_has_no_root
#print axioms Erdos77Paley139.quartic_has_no_monic_quadratic_factors

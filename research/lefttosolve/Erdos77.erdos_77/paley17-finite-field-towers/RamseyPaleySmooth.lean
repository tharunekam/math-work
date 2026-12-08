import RamseyPaley139

namespace Erdos77PaleySmooth

open Erdos77Paley139
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 139) := ⟨by decide +kernel⟩

def kernelColumns : Matrix (Fin 17) (Fin 5) F := fun i j =>
  ((#[132, 109, 1, 121, 122,
     20, 131, 4, 43, 57,
     58, 78, 78, 85, 99,
     23, 1, 98, 136, 44,
     104, 3, 56, 58, 65,
     36, 9, 60, 66, 52,
     28, 39, 11, 133, 38,
     30, 26, 9, 125, 87,
     72, 11, 26, 130, 107,
     114, 122, 121, 113, 108,
     54, 98, 58, 35, 130,
     30, 25, 39, 58, 70,
     1, 0, 0, 0, 0,
     0, 1, 0, 0, 0,
     0, 0, 1, 0, 0,
     0, 0, 0, 1, 0,
     0, 0, 0, 0, 1] : Array ℕ).getD (i.val * 5 + j.val) 0 : ℕ)

def normalInverse : Matrix (Fin 15) (Fin 15) F := fun i j =>
  ((#[0, 10, 10, 46, 33, 0, 26, 135, 48, 0, 103, 116, 0, 10, 0,
     0, 81, 111, 46, 66, 0, 70, 102, 112, 0, 83, 83, 0, 103, 1,
     0, 33, 108, 109, 125, 0, 99, 68, 39, 0, 60, 26, 1, 57, 0,
     0, 41, 74, 135, 14, 0, 93, 73, 19, 0, 68, 31, 71, 54, 81,
     0, 52, 117, 92, 17, 0, 86, 82, 88, 0, 127, 69, 13, 133, 29,
     0, 103, 104, 88, 65, 0, 59, 62, 63, 0, 88, 62, 11, 5, 117,
     0, 24, 47, 53, 129, 0, 32, 106, 138, 0, 7, 96, 71, 110, 5,
     0, 82, 16, 50, 113, 0, 112, 79, 81, 0, 91, 108, 76, 92, 3,
     0, 102, 110, 79, 89, 0, 33, 32, 117, 0, 32, 46, 94, 44, 50,
     0, 133, 40, 41, 65, 0, 85, 17, 133, 0, 117, 102, 45, 51, 89,
     0, 101, 94, 53, 27, 0, 110, 2, 26, 0, 27, 90, 63, 37, 136,
     0, 113, 120, 37, 34, 0, 24, 114, 113, 0, 38, 30, 68, 39, 134,
     1, 27, 131, 89, 109, 0, 123, 40, 32, 0, 78, 87, 128, 29, 22,
     0, 84, 126, 57, 68, 1, 13, 76, 26, 0, 5, 102, 126, 109, 110,
     0, 135, 62, 68, 93, 0, 2, 131, 117, 1, 5, 118, 68, 80, 58] : Array ℕ).getD (i.val * 15 + j.val) 0 : ℕ)

def leftIndex (r : Fin 15) : Fin 5 :=
  ⟨((#[0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4] : Array ℕ).getD r.val 0) % 5, Nat.mod_lt _ (by decide)⟩

def rightIndex (r : Fin 15) : Fin 5 :=
  ⟨((#[0, 1, 2, 3, 4, 1, 2, 3, 4, 2, 3, 4, 3, 4, 4] : Array ℕ).getD r.val 0) % 5, Nat.mod_lt _ (by decide)⟩

def tail (j : Fin 5) : Fin 17 := ⟨12+j.val, by have := j.isLt; omega⟩

def normalMap : Matrix (Fin 15) (Fin 17) F := fun r v =>
  kernelColumns v (leftIndex r) * kernelColumns v (rightIndex r)

def rightInverse : Matrix (Fin 17) (Fin 15) F := fun i j =>
  if h : i.val < 15 then normalInverse ⟨i.val,h⟩ j else 0

private def entries {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem entries_sound {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F)
    (h : entries A B = true) : A = B := by
  unfold entries at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

theorem kernel_equation : witness * kernelColumns = 0 :=
  entries_sound _ _ (by decide +kernel)

theorem normalized_kernel : kernelColumns.submatrix tail id = 1 :=
  entries_sound _ _ (by decide +kernel)

theorem normal_right_inverse : normalMap * rightInverse = 1 :=
  entries_sound _ _ (by decide +kernel)

theorem normal_rank : normalMap.rank = 15 := by
  apply Nat.le_antisymm normalMap.rank_le_height
  have h := Matrix.rank_mul_le_left normalMap rightInverse
  rw [normal_right_inverse, Matrix.rank_one, Fintype.card_fin] at h
  exact h

theorem diagonal_compression (d : Fin 17 → F) (r : Fin 15) :
    (kernelColumns.transpose * Matrix.diagonal d * kernelColumns) (leftIndex r) (rightIndex r)
      = normalMap.mulVec d r := by
  rw [Matrix.mul_apply]
  change (∑ v : Fin 17, (kernelColumns.transpose * Matrix.diagonal d) (leftIndex r) v *
    kernelColumns v (rightIndex r)) =
    ∑ v : Fin 17, (kernelColumns v (leftIndex r) * kernelColumns v (rightIndex r)) * d v
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.mul_diagonal]
  change (kernelColumns v (leftIndex r) * d v) * kernelColumns v (rightIndex r) =
    (kernelColumns v (leftIndex r) * kernelColumns v (rightIndex r)) * d v
  ring

theorem prescribe_normals (values : Fin 15 → F) :
    ∃ d : Fin 17 → F, ∀ r : Fin 15,
      (kernelColumns.transpose * Matrix.diagonal d * kernelColumns) (leftIndex r) (rightIndex r)
        = values r := by
  refine ⟨rightInverse.mulVec values, ?_⟩
  intro r
  rw [diagonal_compression, Matrix.mulVec_mulVec, normal_right_inverse, Matrix.one_mulVec]

end Erdos77PaleySmooth

#print axioms Erdos77PaleySmooth.kernel_equation
#print axioms Erdos77PaleySmooth.normalized_kernel
#print axioms Erdos77PaleySmooth.normal_right_inverse
#print axioms Erdos77PaleySmooth.normal_rank
#print axioms Erdos77PaleySmooth.diagonal_compression
#print axioms Erdos77PaleySmooth.prescribe_normals

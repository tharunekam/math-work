import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace CliqueSchurLift

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

/-- Extend a fitting matrix by an isolated zero square. -/
theorem pad_zero_rank_le (A : Matrix I I F) :
    (Matrix.fromBlocks A (0 : Matrix I J F) 0 (0 : Matrix J J F)).rank ≤ A.rank := by
  classical
  let L : Matrix (I ⊕ J) I F := Matrix.of (Sum.elim
    (fun i j => if i=j then 1 else 0) (fun _ _ => 0))
  let R : Matrix I (I ⊕ J) F := Matrix.of (fun i =>
    Sum.elim (fun j => if i=j then 1 else 0) (fun _ => 0))
  have eq : Matrix.fromBlocks A (0 : Matrix I J F) 0 (0 : Matrix J J F) = L*A*R := by
    ext x y
    cases x <;> cases y <;> simp [L, R, Matrix.mul_apply]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem rank_add_le {U V : Type*} [Fintype U] [Fintype V] (A B : Matrix U V F) :
    (A+B).rank ≤ A.rank+B.rank := by
  classical
  let S := LinearMap.range A.mulVecLin
  let T := LinearMap.range B.mulVecLin
  have h : LinearMap.range (A+B).mulVecLin ≤ S ⊔ T := by
    rintro z ⟨v,rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨v,rfl⟩ ⟨v,rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank S T)

/-- A disjoint all-ones square, including freely chosen diagonal entries,
represents an exact clique and adds at most one unit of rank. -/
theorem pad_clique_rank_le (A : Matrix I I F) :
    (Matrix.fromBlocks A (0 : Matrix I J F) 0 (Matrix.of (fun _ _ : J => (1:F)))).rank ≤
      A.rank + 1 := by
  classical
  let Z := Matrix.fromBlocks A (0 : Matrix I J F) 0 (0 : Matrix J J F)
  let L : Matrix (I ⊕ J) Unit F := Matrix.of
    (Sum.elim (fun _ _ => 0) (fun _ _ => 1))
  let R : Matrix Unit (I ⊕ J) F := Matrix.of (fun _ =>
    Sum.elim (fun _ => 0) (fun _ => 1))
  have eq : Matrix.fromBlocks A (0 : Matrix I J F) 0 (Matrix.of (fun _ _ : J => (1:F))) =
      Z+L*R := by
    ext x y
    cases x <;> cases y <;> simp [Z,L,R,Matrix.mul_apply]
  rw [eq]
  have small : L.rank ≤ 1 := by simpa using L.rank_le_card_width
  exact (rank_add_le Z (L*R)).trans
    (Nat.add_le_add (pad_zero_rank_le A) ((Matrix.rank_mul_le_left _ _).trans small))

end CliqueSchurLift

#print axioms CliqueSchurLift.pad_zero_rank_le
#print axioms CliqueSchurLift.pad_clique_rank_le

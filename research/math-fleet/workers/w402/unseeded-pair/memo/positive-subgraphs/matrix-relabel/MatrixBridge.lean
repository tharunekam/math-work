import MatrixCopy
import OrientedCopy

namespace W402.GrowthProgram

def matrixImage (word : List W402.MatrixSwap.Step) (i : Nat) : Nat :=
  (W402.MatrixSwap.image word ⟨i%22, Nat.mod_lt _ (by decide)⟩).val

private theorem matrixImage_val (word : List W402.MatrixSwap.Step) (i : Fin 22) :
    matrixImage word i.val = (W402.MatrixSwap.image word i).val := by
  have eq : (⟨i.val%22, Nat.mod_lt _ (by decide)⟩ : Fin 22) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  unfold matrixImage
  rw [eq]

theorem valid_of_matrix (word : List W402.MatrixSwap.Step) (small large : Board)
    (checked : W402.MatrixSwap.copyCheck word small.size large.size small.bits large.bits = true) :
    validEither small large (matrixImage word) = true := by
  obtain ⟨two, sizes, inside, injection, edges, marks⟩ := W402.MatrixSwap.copy_sound word _ _ _ _ checked
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨two, sizes, ?_, ?_, ?_⟩
    · intro i bound
      simpa only [matrixImage_val] using inside i bound
    · intro i j _ _ same
      simp only [matrixImage_val] at same
      exact injection i j same
    · intro i j edge
      simpa only [adjacent, matrixImage_val] using edges i j edge
  · exact decide_eq_true marks

theorem matrix_copy_placement {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (placement : Placement edge a b large) (word : List W402.MatrixSwap.Step)
    (checked : W402.MatrixSwap.copyCheck word small.size large.size small.bits large.bits = true) :
    Nonempty (Placement edge a b small) ∨ Nonempty (Placement edge b a small) :=
  placement.eitherCopy (matrixImage word) (valid_of_matrix word small large checked)

end W402.GrowthProgram

#print axioms W402.GrowthProgram.valid_of_matrix
#print axioms W402.GrowthProgram.matrix_copy_placement

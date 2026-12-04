import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace W01MO364725.SplitTree

/-- The eight columns in the four coordinates obtained by splitting the tree. -/
def chart (y w hp hm : ℤ) : Matrix (Fin 4) (Fin 8) ℤ :=
  !![0,   0, 1, 1, 0,  0, 1,  1;
     1,   1, 0, 0, 2, -2, 2, -2;
     2,  -2, 2, -2, 1, 1, 0,  0;
     y, -1-w, 1, -y-w, hp, hm, 0, 0]

local macro "check_det" : tactic =>
  `(tactic| (rw [Matrix.det_succ_row_zero]; simp only [Matrix.det_fin_three]; decide +kernel))

/-- The determinant below is Mathlib's integral determinant, evaluated by cofactor
expansion along the first row and the ordinary three-by-three determinant identity. -/
theorem unit_minor (y w hp hm : ℤ)
    (hy : y = 0 ∨ y = 1) (hw : w = 0 ∨ w = 1)
    (hp_bit : hp = 0 ∨ hp = 1) (hm_bit : hm = 0 ∨ hm = 1) :
    ∃ a b c d : Fin 8, a < b ∧ b < c ∧ c < d ∧
      let M := (chart y w hp hm).submatrix id ![a, b, c, d]
      M.det = 1 ∨ M.det = -1 := by
  rcases hy with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases hp_bit with rfl | rfl <;> rcases hm_bit with rfl | rfl
  · exact ⟨1, 2, 4, 6, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 1, 2, 5, by decide, by decide, by decide, Or.inl (by check_det)⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 1, 2, 5, by decide, by decide, by decide, Or.inl (by check_det)⟩
  · exact ⟨1, 2, 4, 7, by decide, by decide, by decide, Or.inl (by check_det)⟩
  · exact ⟨0, 2, 5, 6, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 2, 4, 5, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 2, 4, 5, by decide, by decide, by decide, Or.inl (by check_det)⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide, Or.inl (by check_det)⟩
  · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, Or.inr (by check_det)⟩
  · exact ⟨0, 2, 4, 5, by decide, by decide, by decide, Or.inl (by check_det)⟩
  · exact ⟨0, 2, 4, 7, by decide, by decide, by decide, Or.inl (by check_det)⟩

#print axioms unit_minor

end W01MO364725.SplitTree

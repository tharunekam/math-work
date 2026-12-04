import Arithmetic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace W01MO364725.RainbowCore

/-- The ten participating triangle types in the first three coordinates. -/
def types : Matrix (Fin 3) (Fin 10) ℤ :=
  !![0,  0, 0,  0, 0, 0,  1,  1,  1, 1;
     0,  1, 1,  2, 2, 3, -1, -1,  1, 1;
     3, -2, 2, -1, 1, 0, -1,  1, -1, 1]

/-- The fourth row records the signed contribution on one side of the tree cut. -/
def chart (δ : Fin 10 → ℤ) : Matrix (Fin 4) (Fin 10) ℤ :=
  Matrix.of ![types 0, types 1, types 2, δ]

def minor (δ : Fin 10 → ℤ) (a b c d : Fin 10) : ℤ :=
  ((chart δ).submatrix id ![a,b,c,d]).det

private theorem det_1 (δ : Fin 10 → ℤ) :
    minor δ 1 3 7 8 = -2 * δ 1 - 2 * δ 3 - 3 * δ 7 + 3 * δ 8 := by
  unfold minor
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1 : ℤ) * δ 1 * 2 + (1 : ℤ) * δ 3 * (-2) + (-1 : ℤ) * δ 7 * 3 + (1 : ℤ) * δ 8 * 3 = _
  ring

private theorem det_2 (δ : Fin 10 → ℤ) :
    minor δ 2 3 6 9 = 6 * δ 2 + 2 * δ 3 + 5 * δ 6 - 5 * δ 9 := by
  unfold minor
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1 : ℤ) * δ 2 * (-6) + (1 : ℤ) * δ 3 * 2 + (-1 : ℤ) * δ 6 * (-5) + (1 : ℤ) * δ 9 * (-5) = _
  ring

private theorem det_3 (δ : Fin 10 → ℤ) :
    minor δ 3 5 6 7 = 6 * δ 3 - 4 * δ 5 - 3 * δ 6 + 3 * δ 7 := by
  unfold minor
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1 : ℤ) * δ 3 * (-6) + (1 : ℤ) * δ 5 * (-4) + (-1 : ℤ) * δ 6 * 3 + (1 : ℤ) * δ 7 * 3 = _
  ring

private theorem det_4 (δ : Fin 10 → ℤ) :
    minor δ 3 5 8 9 = 6 * δ 3 - 4 * δ 5 - 3 * δ 8 + 3 * δ 9 := by
  unfold minor
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1 : ℤ) * δ 3 * (-6) + (1 : ℤ) * δ 5 * (-4) + (-1 : ℤ) * δ 8 * 3 + (1 : ℤ) * δ 9 * 3 = _
  ring

private theorem det_5 (δ : Fin 10 → ℤ) :
    minor δ 4 5 6 8 = 2 * δ 5 + 3 * δ 6 - 3 * δ 8 := by
  unfold minor
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1 : ℤ) * δ 4 * 0 + (1 : ℤ) * δ 5 * 2 + (-1 : ℤ) * δ 6 * (-3) + (1 : ℤ) * δ 8 * (-3) = _
  ring

private theorem det_6 (δ : Fin 10 → ℤ) :
    minor δ 4 5 7 9 = 2 * δ 5 + 3 * δ 7 - 3 * δ 9 := by
  unfold minor
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  change (-1 : ℤ) * δ 4 * 0 + (1 : ℤ) * δ 5 * 2 + (-1 : ℤ) * δ 7 * (-3) + (1 : ℤ) * δ 9 * (-3) = _
  ring

/-- At a split satisfying either of the two forced tetrahedron relations, the
actual ten-column matrix has a square minor of determinant one or minus one. -/
theorem unit_minor (δ : Fin 10 → ℤ)
    (bounds : ∀ i, min 0 (types 1 i) ≤ δ i ∧ δ i ≤ max 0 (types 1 i))
    (middle : δ 5 = 1 ∨ δ 5 = 2)
    (tetra : (-δ 7 ≠ δ 8 ∧ δ 2 - δ 7 + δ 8 = δ 5) ∨
             (-δ 6 ≠ δ 9 ∧ δ 1 - δ 6 + δ 9 = δ 5)) :
    ∃ a b c d : Fin 10, a < b ∧ b < c ∧ c < d ∧
      let M := (chart δ).submatrix id ![a,b,c,d]
      M.det = 1 ∨ M.det = -1 := by
  have cases := arithmetic_cover (δ 1) (δ 2) (δ 3) (δ 5) (δ 6) (δ 7) (δ 8) (δ 9)
    (bounds 3) middle (bounds 6) (bounds 7) (bounds 8) (bounds 9) tetra
  rcases cases with h | h | h | h | h | h
  · refine ⟨1, 3, 7, 8, by decide, by decide, by decide, ?_⟩
    change SignedUnit (minor δ 1 3 7 8)
    rwa [det_1]
  · refine ⟨2, 3, 6, 9, by decide, by decide, by decide, ?_⟩
    change SignedUnit (minor δ 2 3 6 9)
    rwa [det_2]
  · refine ⟨3, 5, 6, 7, by decide, by decide, by decide, ?_⟩
    change SignedUnit (minor δ 3 5 6 7)
    rwa [det_3]
  · refine ⟨3, 5, 8, 9, by decide, by decide, by decide, ?_⟩
    change SignedUnit (minor δ 3 5 8 9)
    rwa [det_4]
  · refine ⟨4, 5, 6, 8, by decide, by decide, by decide, ?_⟩
    change SignedUnit (minor δ 4 5 6 8)
    rwa [det_5]
  · refine ⟨4, 5, 7, 9, by decide, by decide, by decide, ?_⟩
    change SignedUnit (minor δ 4 5 7 9)
    rwa [det_6]

#print axioms arithmetic_cover
#print axioms unit_minor

end W01MO364725.RainbowCore

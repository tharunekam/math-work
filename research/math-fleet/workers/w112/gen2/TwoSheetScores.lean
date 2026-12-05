import Mathlib

/-! Exact signed two-sheet scores. The lists are the attainable signed sums
after keeping a tree in each unbalanced cycle, up to simultaneous negation
of all coordinates in a sheet. -/
namespace W112.TwoSheetScores

def first : Fin 7 → ℤ × ℤ := ![(3, 0), (3, 2), (3, 4), (1, 4), (-1, 4), (-3, 4), (-3, 2)]

def second : Fin 17 → ℤ × ℤ := ![(6, 9), (6, 7), (6, 5), (6, 3), (6, 1), (6, -1), (6, -3), (6, -5), (6, -7), (6, -9), (6, -11), (4, -11), (2, -11), (0, -11), (-2, -11), (-4, -11), (-4, -9)]

def cross (u v : ℤ × ℤ) : ℤ := u.1*v.2-u.2*v.1

def reduced (i : Fin 7) (j : Fin 17) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(first i).1, (second j).1; (first i).2, (second j).2]

theorem determinant (i : Fin 7) (j : Fin 17) :
    (reduced i j).det = cross (first i) (second j) := by
  simp [reduced,cross,Matrix.det_fin_two,mul_comm]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
private theorem all_pairs : ∀ (i : Fin 7) (j : Fin 17),
    (cross (first i) (second j)) % 2 = 1 ∧
      ((cross (first i) (second j)) ≤ -3 ∨ 3 ≤ cross (first i) (second j)) := by decide

theorem odd_without_unit (i : Fin 7) (j : Fin 17) :
    (reduced i j).det % 2 = 1 ∧ (reduced i j).det ≠ 1 ∧ (reduced i j).det ≠ -1 := by
  rw [determinant]
  obtain ⟨odd,bound⟩ := all_pairs i j
  exact ⟨odd,by omega,by omega⟩

theorem three_is_attained : (reduced 0 4).det = 3 := by
  rw [determinant]
  decide

/-- The odd determinant three and the two ordinary unbalanced-cycle
determinants of absolute value two have coprime product and odd witness. -/
theorem witness_coprime : IsCoprime (reduced 0 4).det ((2:ℤ)*2) := by
  rw [three_is_attained]
  exact ⟨-1,1,by norm_num⟩

end W112.TwoSheetScores

import CubeGridReduction

namespace CubeGridResearch

/-- This positive square has exactly eight cubic entries; its ninth value
    is determined by the line sum and lies strictly between two cubes. -/
def nearGrid : Grid :=
  ⟨682^3,51^3,165^3,72^3,678^3,214^3,162^3,10040941,675^3⟩

theorem near_missing_not_cube : ¬ ∃ n : Nat, n^3 = 10040941 := by
  rintro ⟨n,hn⟩
  by_cases h : n ≤ 215
  · have H := Nat.pow_le_pow_left h 3
    have hu : 215^3 < (10040941 : Nat) := by decide
    omega
  · have h' : 216 ≤ n := by omega
    have H := Nat.pow_le_pow_left h' 3
    have hl : (10040941 : Nat) < 216^3 := by decide
    omega

theorem eight_cube_near_square :
    nearGrid.semiMagic ∧ nearGrid.cells.Nodup ∧
    nearGrid.cells.all (fun x => decide (0 < x)) = true ∧
    ¬ (∃ n : Nat, n^3 = nearGrid.h) := by
  refine ⟨⟨321839344,?_⟩,?_,?_,near_missing_not_cube⟩ <;> decide

#print axioms near_missing_not_cube
#print axioms eight_cube_near_square

end CubeGridResearch

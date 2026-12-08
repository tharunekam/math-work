import Mathlib

namespace Erdos132.FiveLineNorms

/-- Every point off the residue real axis sees an axis point in each of the two
nonsquare norm banks. The axial form is x²+2y² in the stable field of order 25. -/
theorem witnesses (x y : ZMod 5) (hy : y ≠ 0) :
    ∃ a b : ZMod 5,
      (x - a)^2 + 2*y^2 = 2 ∧ (x - b)^2 + 2*y^2 = 3 := by
  have hs : 2*y^2 = 2 ∨ 2*y^2 = 3 := by
    fin_cases y <;> norm_num at *
  rcases hs with h | h
  · refine ⟨x, x+1, ?_, ?_⟩
    · simpa using h
    · rw [h]
      ring
  · refine ⟨x+2, x, ?_, ?_⟩
    · rw [h]
      have hx : x - (x+2) = -2 := by ring
      rw [hx]
      norm_num
    · simpa using h

/-- At a point of the full five-element residue line, each axial norm has
two different marked neighbors. -/
theorem axial_neighbors (x : ZMod 5) :
    ∃ a b c d : ZMod 5,
      a ≠ b ∧ c ≠ d ∧
      (x-a)^2 = 1 ∧ (x-b)^2 = 1 ∧
      (x-c)^2 = 4 ∧ (x-d)^2 = 4 := by
  refine ⟨x-1, x+1, x-2, x+2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz : (1 : ZMod 5) = -1 := by linear_combination -h
    norm_num at hz
  · intro h
    have hz : (2 : ZMod 5) = -2 := by linear_combination -h
    norm_num at hz
  all_goals ring

end Erdos132.FiveLineNorms

import Mathlib

namespace Fleet661

/-- Research-only normalized reflection across the side joining (1,0) and (0,1). -/
theorem normalized_adjacent_reflection (x y u v : ℝ)
    (h₁ : (x-1)^2+y^2 = (u-1)^2+v^2)
    (h₂ : x^2+(y-1)^2 = u^2+(v-1)^2) :
    (u=x ∧ v=y) ∨ (u=1-y ∧ v=1-x) := by
  have hl : x-y=u-v := by nlinarith only [h₁, h₂]
  have hp : (x-u)*(x+u+y+v-2)=0 := by
    calc
      (x-u)*(x+u+y+v-2) =
          (x-1)^2+y^2-((u-1)^2+v^2) := by
            rw [show y=v+x-u by linarith]
            ring
      _ = 0 := sub_eq_zero.mpr h₁
  rcases mul_eq_zero.mp hp with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- A point with both coordinates nonzero cannot lie on two nonparallel
square-side residue lines when four is nonzero in the field. -/
theorem square_side_residue_exclusion {F : Type*} [Field F]
    (x y : F) (hfour : (4:F) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : (x+y)^2=1) (hm : (x-y)^2=1) : False := by
  have hz : 4*x*y=0 := by linear_combination hp - hm
  exact (mul_ne_zero (mul_ne_zero hfour hx) hy) hz

/-- The reflection is congruent to its input only on the side itself. -/
theorem normalized_reflection_fixed {F : Type*} [Field F] (x y : F) :
    ((1-y=x) ∧ (1-x=y)) ↔ x+y=1 := by
  constructor
  · intro h
    linear_combination -h.1
  · intro h
    constructor <;> linear_combination -h

end Fleet661

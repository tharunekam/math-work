import Mathlib

namespace Fleet661

/-- Exact squared distance from the axial pin to one folded line branch. -/
theorem folded_line_square (L t x y s j : ℤ) :
    (L*x+t*y+(L^2+t^2)*s-L*(x+2*L*j))^2+
      (L*(y+2*t*j))^2 =
    (L^2+t^2)*(L^2*(2*j-s)^2+(y+t*s)^2) := by
  ring

/-- The reflected branch has the same attained label. -/
theorem folded_line_reflect (L t x y s j : ℤ) :
    (L*x+t*y+(L^2+t^2)*s-L*(x+2*L*j))^2+
      (-(L*(y+2*t*j)))^2 =
    (L^2+t^2)*(L^2*(2*j-s)^2+(y+t*s)^2) := by
  ring

/-- Indices j and s-j have the same folded-line label. -/
theorem folded_line_paired (L t y s j : ℤ) :
    L^2*(2*j-s)^2+(y+t*s)^2 =
      L^2*(2*(s-j)-s)^2+(y+t*s)^2 := by
  ring

/-- Exact inter-pin collision forces the radial residue congruence. -/
theorem folded_line_collision_dvd (L t y s u j k : ℤ)
    (h : L^2*(2*j-s)^2+(y+t*s)^2 =
      L^2*(2*k-u)^2+(y+t*u)^2) :
    L^2 ∣ t*(s-u)*(2*y+t*(s+u)) := by
  refine ⟨(2*k-u)^2-(2*j-s)^2, ?_⟩
  linear_combination h

/-- A fixed pin has at most two different index preimages of a label. -/
theorem folded_line_same_pin (L t y s j k : ℤ) (hL : L ≠ 0)
    (h : L^2*(2*j-s)^2+(y+t*s)^2 =
      L^2*(2*k-s)^2+(y+t*s)^2) : j=k ∨ j+k=s := by
  have hz : L^2*(4*((j-k)*(j+k-s)))=0 := by
    linear_combination h
  have hL2 : L^2 ≠ 0 := pow_ne_zero 2 hL
  have hz' := (mul_eq_zero.mp hz).resolve_left hL2
  have h4 : (4:ℤ) ≠ 0 := by norm_num
  have hz'' := (mul_eq_zero.mp hz').resolve_left h4
  rcases mul_eq_zero.mp hz'' with hj | hk
  · left
    omega
  · right
    omega

end Fleet661

import Init

namespace PellPrincipalPart

/-- The cleared remainder at an integral input is a multiple of its denominator. -/
theorem scaled_remainder {x scale offset num den : Int}
    (h : scale*x*den = num + offset*den) :
    (scale*x - offset)*den = num := by
  rw [Int.sub_mul]
  omega

/-- A cleared remainder strictly between two consecutive integer multiples excludes the input. -/
theorem exclude_integral_input {x scale offset num den floor : Int} (hd : 0 < den)
    (h : scale*x*den = num + offset*den)
    (low : floor*den < num) (high : num < (floor+1)*den) : False := by
  have same := scaled_remainder h
  by_cases upper : scale*x-offset ≤ floor
  · have ordered := Int.mul_le_mul_of_nonneg_right upper (Int.le_of_lt hd)
    omega
  · have lower : floor+1 ≤ scale*x-offset := by omega
    have ordered := Int.mul_le_mul_of_nonneg_right lower (Int.le_of_lt hd)
    omega

#print axioms scaled_remainder
#print axioms exclude_integral_input
end PellPrincipalPart

import Mathlib

namespace Fleet661

/-- The square of the conjugate split coordinate is determined by the norm
when the square of the first split coordinate is one. -/
theorem binary_split_conjugate_square {F : Type*} [Field F]
    (a b c d : F) (ha : a^2 = 1) (hc : c^2 = 1)
    (hn : a*b = c*d) : b^2 = d^2 := by
  calc
    b^2 = a^2*b^2 := by rw [ha, one_mul]
    _ = (a*b)^2 := by ring
    _ = (c*d)^2 := by rw [hn]
    _ = c^2*d^2 := by ring
    _ = d^2 := by rw [hc, one_mul]

/-- Product of the two squared chord lengths is bounded by four times
the squared common squared norm. -/
theorem equal_norm_chord_product_bound (x y u v t : ℝ)
    (h1 : x^2+y^2 = t) (h2 : u^2+v^2 = t) :
    ((x-u)^2+(y-v)^2)*((x+u)^2+(y+v)^2) ≤ 4*t^2 := by
  have hsum : (x-u)^2+(y-v)^2+((x+u)^2+(y+v)^2) = 4*t := by
    nlinarith [h1,h2]
  have hsq := sq_nonneg (((x-u)^2+(y-v)^2)-((x+u)^2+(y+v)^2))
  have hsum2 : ((x-u)^2+(y-v)^2+((x+u)^2+(y+v)^2))^2 = (4*t)^2 := by rw [hsum]
  nlinarith [hsq,hsum2]

/-- Norm multiplicativity for the difference of complex squares, written
as a real polynomial identity. -/
theorem square_difference_norm_identity (x y u v : ℝ) :
    ((x^2-y^2)-(u^2-v^2))^2+(2*x*y-2*u*v)^2 =
      ((x-u)^2+(y-v)^2)*((x+u)^2+(y+v)^2) := by ring

end Fleet661

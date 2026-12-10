import Mathlib

namespace Fleet661

/-- Multiplication by the conjugate of an equal-norm axis. -/
theorem crossAxis_scaled_distance (a b q x u v : ℤ) :
    (a^2+b^2)*((q*(a*x-b*q)-u)^2+(q*(b*x+a*q)-v)^2)=
      ((a^2+b^2)*q*x-(a*u+b*v))^2+
      ((a^2+b^2)*q^2-(a*v-b*u))^2 := by
  ring

/-- Equality of two reflected-pair distance progressions is an exact divisor equation. -/
theorem crossAxis_difference_factor (W x y a b v w : ℤ) :
    (W*x-a)^2+v^2=(W*y-b)^2+w^2 ↔
    (W*(x-y)-a+b)*(W*(x+y)-a-b)=w^2-v^2 := by
  constructor <;> intro h <;> linear_combination h

end Fleet661

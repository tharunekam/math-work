import Mathlib

namespace W122.HigherAffineInputs

theorem regular_input (a b R : ℤ) :
    (1+a*R)*(1+b*R)*(1+(a+b+a*b*R)*R) = ((1+a*R)*(1+b*R))^2 := by ring

theorem third_input_product (a b R h k : ℚ) (hb : b*h = k*(1+a*h)) :
    (1+a*h)*(1+b*h)*(1+(a+b+a*b*R)*h) =
      (1+a*h)^2*(1+b*h)*(1+k*(1+a*R)) := by
  have hc : 1+(a+b+a*b*R)*h = (1+a*h)*(1+k*(1+a*R)) := by
    linear_combination (1+a*R)*hb
  rw [hc]
  ring

theorem norm_identity (R h k b : ℤ) :
    (2*h*R*b + R-h*k)^2 - 4*h*R*((1+h*b)*(R*b-k)) = (R+h*k)^2 := by ring

theorem first_unit (t : ℤ) :
    let u := 2*t^2+1
    (2*u^2-1)^2 - (2*(u+1))*(2*u*t)^2 = 1 := by
  dsimp
  ring

theorem second_unit (t : ℤ) :
    let u := t^2+2
    u^2-(u+2)*t^2 = 4 := by
  dsimp
  ring

end W122.HigherAffineInputs

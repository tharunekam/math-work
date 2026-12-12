import Mathlib
namespace W32ProductRadial

theorem block_real_parts (m q t : ℤ) :
    (m*t-q*t) = (m-q)*t ∧ (m*t+q*t) = (m+q)*t := by
  constructor <;> ring

theorem norm_bezout_general (m q t : ℤ) :
    q^2*(m^2*t^2+1)-m^2*(q^2*t^2+1) = q^2-m^2 := by ring

theorem coupling_general (c d r t Q : ℤ) :
    4*Q*(c*r*(-d*t))^2 = 4*Q*(d*r*(c*t))^2 := by ring

theorem triple_real_linear_mod (x y z a b c : ℤ) :
    (x*y*z-x*b*c-a*y*c-a*b*z) - (-(x*b*c+a*y*c+a*b*z)) = x*y*z := by ring

end W32ProductRadial

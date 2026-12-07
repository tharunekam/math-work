import Mathlib

namespace Fleet661

theorem affine_motion_norm_expansion (x y u v t : ℝ) :
    (x+t*u)^2+(y+t*v)^2 =
      x^2+y^2+2*t*(x*u+y*v)+t^2*(u^2+v^2) := by ring

theorem affine_motion_similarity_norm (x y a b t : ℝ) :
    (x+t*(a*x-b*y))^2+(y+t*(b*x+a*y))^2 =
      (1+2*a*t+(a^2+b^2)*t^2)*(x^2+y^2) := by ring

theorem affine_motion_anchor_elimination (t : ℤ) :
    16*(t^2+1)-(4*t-2)*(4*t+2)=20 := by ring

theorem affine_motion_anchor_difference (t : ℤ) :
    ((2*t+1)^2+1)-4*(t^2+1)=4*t-2 := by ring

theorem affine_motion_polar_coeff (x y a b c d e f : ℝ) :
    x*(a*x+b*y+e)+y*(c*x+d*y+f) =
      a*x^2+(b+c)*x*y+d*y^2+e*x+f*y := by ring

end Fleet661

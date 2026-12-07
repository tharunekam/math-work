import Mathlib

namespace Fleet661

-- Elementary interfaces for the monochromatic replica argument.
theorem replica_norm_expansion (a b x y t : ℝ) :
    (a*x-b*y)^2 + (b*x+a*y+t)^2 =
      (a^2+b^2)*(x^2+y^2)+2*t*(b*x+a*y)+t^2 := by
  ring

theorem replica_second_difference (x y : ℤ) :
    (x^2+(y-1)^2)+(x^2+(y+1)^2)-2*(x^2+y^2) = 2 := by
  ring

theorem replica_odd_difference (x y : ℤ) :
    (x^2+(y+1)^2)-(x^2+y^2) = 2*y+1 := by
  ring

theorem replica_rank_one_identity (a b t : ℝ) :
    (a^2+b^2)*t^2 = (t*a)^2+(t*b)^2 := by
  ring

end Fleet661

import Mathlib

namespace Erdos661SingletonRepartition

theorem equal_product_difference (u v u' v' L : ℤ)
    (h : u * v = L) (h' : u' * v' = L) :
    (u - u') * (v - v') * u * u' = -L * (u - u')^2 := by
  calc
    _ = (u - u') * (u' * (u * v - L) - u * (u' * v' - L)) -
        L * (u - u')^2 := by ring
    _ = _ := by rw [h, h']; ring

theorem quarter_turn_sharp_norm (a b x y : ℤ) :
    ((a*x-b*y)-(a*y-b*x))^2 + ((a*y+b*x)-(a*x+b*y))^2 =
      2*(a^2+b^2)*(x-y)^2 := by ring

theorem partial_flip_collision (x y z w : ℤ) :
    (x+y)^2+(z+w)^2-((x-y)^2+(z-w)^2) = 4*(x*y+z*w) := by ring

theorem partial_flip_eq_iff (x y z w : ℤ) :
    (x+y)^2+(z+w)^2 = (x-y)^2+(z-w)^2 ↔ x*y+z*w=0 := by
  have h := partial_flip_collision x y z w
  omega

end Erdos661SingletonRepartition

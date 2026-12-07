import Mathlib

namespace Fleet661

theorem relative_rotation_norm_expand (ax ay bx byCoord u v : ℤ) :
    ((v*ax+u*ay)-(v*bx-u*byCoord))^2 +
      ((v*ay-u*ax)-(v*byCoord+u*bx))^2 =
    ((ax+bx)^2+(ay+byCoord)^2)*u^2 -
      4*(ay*bx-ax*byCoord)*u*v +
      ((ax-bx)^2+(ay-byCoord)^2)*v^2 := by
  ring

theorem relative_rotation_label_recover (s x y s' x' y' : ℤ)
    (h₁ : s+2*x = s'+2*x') (h₂ : -4*y = -4*y')
    (h₃ : s-2*x = s'-2*x') : s=s' ∧ x=x' ∧ y=y' := by
  omega

theorem relative_rotation_split_component (ax ay bx byCoord u v r : ℤ)
    (hr : r^2 = -1) :
    (v*ax+u*ay)-(v*bx-u*byCoord) +
      r*((v*ay-u*ax)-(v*byCoord+u*bx)) =
      v*((ax-bx)+r*(ay-byCoord)) - r*u*((ax+bx)+r*(ay+byCoord)) := by
  linear_combination u*(ay+byCoord)*hr

theorem relative_rotation_equal_norm_scale (x y u v : ℤ) :
    (v*x+u*y)^2+(v*y-u*x)^2 = (u^2+v^2)*(x^2+y^2) := by
  ring

theorem relative_rotation_primitive_anchor (u v : ℤ) :
    (v*1+u*0-(v*1-u*0))^2 + (v*0-u*1-(v*0+u*1))^2 = 4*u^2 ∧
    (v*2+u*0-(v*1-u*0))^2 + (v*0-u*2-(v*0+u*1))^2 = v^2+9*u^2 := by
  constructor <;> ring

end Fleet661

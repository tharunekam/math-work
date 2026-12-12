import Mathlib

namespace W32RadialSupport

-- Algebra behind the exact same-layer factorization; uncompiled research interface.
theorem same_layer_factor (a b x y s : ℤ) :
    (s * (a*x-b*y) + s * (a*x+b*y))^2 +
    (s * (a*y+b*x) + s * (-a*y+b*x))^2 =
      4*(a^2+b^2)*(s*x)^2 := by ring

theorem exceptional_radial_real_parts :
    (17 : ℤ) * (1*4-2*15) = -(13*(1*4+2*15)) := by norm_num

theorem exceptional_radial_norm (Q R : ℤ) :
    4*Q*(17*26*R)^2 = 4*Q*(13*34*R)^2 := by ring

end W32RadialSupport

import Mathlib

/-! Research-only elementary interfaces for private nonreal Gaussian poles. -/
namespace Fleet661ComplexPoles

theorem complexPole_norm_mul (a b c d : ℤ) :
    (a*c-b*d)^2 + (a*d+b*c)^2 =
      (a^2+b^2)*(c^2+d^2) := by ring

theorem complexPole_switch_norm (x u v : ℤ) :
    (x-u)^2+v^2 = (x-u)^2+(-v)^2 := by ring

theorem complexPole_interpolation_cross (a b c d : ℤ) :
    (a*c+b*d)*c - (b*c-a*d)*d = a*(c^2+d^2) := by ring

theorem complexPole_interpolation_cross_im (a b c d : ℤ) :
    (a*c+b*d)*d + (b*c-a*d)*c = b*(c^2+d^2) := by ring

theorem complexPole_triangle_growth_certificate :
    (20 : ℕ)*3^19 > 21*2^30 := by norm_num

theorem complexPole_cutoff_gap :
    (2 : ℚ)*(11/30-1/3)^2 = 1/450 := by norm_num

end Fleet661ComplexPoles

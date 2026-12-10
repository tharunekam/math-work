import Mathlib

namespace Fleet661

/-- A pair equidistant at the base point with perpendicular difference is equidistant
at every point on the affine pin line. -/
theorem crossAngle_line_witness (ax ay ux uy bx by cx cy t : ℤ)
    (hd : ux*(bx-cx)+uy*(by-cy)=0)
    (h : (ax-bx)^2+(ay-by)^2=(ax-cx)^2+(ay-cy)^2) :
    (ax+t*ux-bx)^2+(ay+t*uy-by)^2=
      (ax+t*ux-cx)^2+(ay+t*uy-cy)^2 := by
  linear_combination h-2*t*hd

/-- Conversely two distinct pins force the perpendicular-difference condition. -/
theorem crossAngle_two_pins_force_axis (ax ay ux uy bx by cx cy t s : ℤ)
    (hne : s ≠ t)
    (ht : (ax+t*ux-bx)^2+(ay+t*uy-by)^2=
      (ax+t*ux-cx)^2+(ay+t*uy-cy)^2)
    (hs : (ax+s*ux-bx)^2+(ay+s*uy-by)^2=
      (ax+s*ux-cx)^2+(ay+s*uy-cy)^2) :
    ux*(bx-cx)+uy*(by-cy)=0 := by
  have h : (2*(s-t))*(ux*(bx-cx)+uy*(by-cy))=0 := by
    linear_combination ht-hs
  have h2 : 2*(s-t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  exact (mul_eq_zero.mp h).resolve_left h2

/-- The scaled Cramer solution for two line directions: first coordinate. -/
theorem crossAngle_cramer_first (a b c d e f : ℤ) :
    (a*d-b*c)*e=(e*d-f*c)*a+(a*f-b*e)*c := by ring

/-- The scaled Cramer solution for two line directions: second coordinate. -/
theorem crossAngle_cramer_second (a b c d e f : ℤ) :
    (a*d-b*c)*f=(e*d-f*c)*b+(a*f-b*e)*d := by ring

/-- Complementary intersection, first coordinate; the sign-plus version follows
by replacing T with -T. -/
theorem crossAngle_complement_first (a b T v : ℤ) (h : a*v=b*(T^2-1)) :
    a*(T^2-1)*(2*T+v)-b*((1+T^2)^2-2*T*(2*T+v))=
    a*(T^2-1)*(2*T-v)+b*((1+T^2)^2-2*T*(2*T-v)) := by
  linear_combination 2*(T^2-1)*h

/-- Complementary intersection, second coordinate. -/
theorem crossAngle_complement_second (a b T v : ℤ) (h : a*v=b*(T^2-1)) :
    b*(T^2-1)*(2*T+v)+a*((1+T^2)^2-2*T*(2*T+v))=
    -b*(T^2-1)*(2*T-v)+a*((1+T^2)^2-2*T*(2*T-v)) := by
  linear_combination (-4*T)*h

end Fleet661

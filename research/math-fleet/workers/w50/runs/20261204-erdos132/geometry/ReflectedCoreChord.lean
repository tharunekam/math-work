import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ReflectedCoreChord

/-- Two matching squared distances to distinct unit chord endpoints force the
other solution to be the reflection of the known solution. The independent
variables y and s allow the polynomial identity to be used in split coordinates. -/
theorem second_solution {a b x y t s : ℂ} (hab : a ≠ b) (hxt : x ≠ t)
    (ha : (x-a)*(a*y-1) = (t-a)*(a*s-1))
    (hb : (x-b)*(b*y-1) = (t-b)*(b*s-1)) :
    x = a+b-a*b*s := by
  have hv : (a-b)*(a*b*(y-s)-(x-t)) = 0 := by
    linear_combination a * hb - b * ha
  have hl := (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hab)
  have hprod : (x-t)*(x+a*b*s-a-b) = 0 := by
    linear_combination b * ha + (a-x) * hl
  have hr := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxt)
  linear_combination hr

/-- The complex squared-distance equality at each unit anchor implies the
explicit reflected coordinate a+b−ab conjugate(t). -/
theorem from_squared_distances {a b x t : ℂ} (hab : a ≠ b) (hxt : x ≠ t)
    (ua : a * star a = 1) (ub : b * star b = 1)
    (ha : (x-a)*(star x-star a) = (t-a)*(star t-star a))
    (hb : (x-b)*(star x-star b) = (t-b)*(star t-star b)) :
    x = a+b-a*b*star t := by
  apply second_solution (y := star x) hab hxt
  · linear_combination a * ha + (x-t) * ua
  · linear_combination b * hb + (x-t) * ub

/-- A common real radial root of two quadratic equations annihilates the
closed-form quadratic resultant, including leading coefficient degeneracies. -/
theorem radial_resultant {a b c d e f t : ℝ}
    (hn : a+b*t+c*t^2 = 0) (hf : d+e*t+f*t^2 = 0) :
    (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e) = 0 := by
  have ha : a = -b*t-c*t^2 := by linear_combination hn
  have hd : d = -e*t-f*t^2 := by linear_combination hf
  rw [ha, hd]
  ring

#print axioms second_solution
#print axioms from_squared_distances
#print axioms radial_resultant

end Erdos132.ReflectedCoreChord

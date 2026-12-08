import Mathlib

namespace Erdos132.FiveAdicLiftAlgebra

variable {R k : Type*}

def quad [CommRing R] (x y : R) : R := x^2+2*y^2

def variation [CommRing R] (x y u v : R) : R := 2*x*u+4*y*v

theorem expand [CommRing R] (x y u v t : R) :
    quad (x+t*u) (y+t*v) - quad x y =
      t*(variation x y u v+t*quad u v) := by
  unfold quad variation
  ring

/-- Equal physical norms agree in the first tangent chart. The carry is
the difference of the two integer base norms after division by the scale. -/
theorem equal_tangent [CommRing R] [IsDomain R] [CommRing k]
    (red : R →+* k) (t carry : R) (nonzero : t ≠ 0)
    (small : red t = 0) (carry_zero : red carry = 0)
    (x y u v X Y U V : R) (base : quad x y - quad X Y = t*carry)
    (measured : quad (x+t*u) (y+t*v) = quad (X+t*U) (Y+t*V)) :
    red (variation x y u v) = red (variation X Y U V) := by
  have left := expand x y u v t
  have right := expand X Y U V t
  have h : t*(variation x y u v - variation X Y U V +
      carry + t*(quad u v - quad U V)) = 0 := by
    linear_combination measured - left + right - base
  have hz := (mul_eq_zero.mp h).resolve_left nonzero
  have image := congrArg red hz
  simpa [map_add,map_sub,map_mul,small,carry_zero,sub_eq_zero] using image

/-- The norm difference at the four endpoints of two displacements is
bilinear in both displacements, including its exact second-order scale. -/
theorem mixed [CommRing R] (x y a b c d t : R) :
    quad x y - quad (x-t*a) (y-t*b) - quad (x+t*c) (y+t*d) +
      quad (x-t*a+t*c) (y-t*b+t*d) = -2*t^2*(a*c+2*b*d) := by
  unfold quad
  ring

/-- A mixed difference equal to the gap between two true squared hues
forces their first codes to agree below the old scale. -/
theorem collapsed_gap [CommRing R] [IsDomain R] [CommRing k]
    (red : R →+* k) (t d a b w : R) (nonzero : t ≠ 0)
    (old : red d = 0) (gap : t*(a-b) = t*d*w) : red a = red b := by
  have z : t*((a-b)-d*w)=0 := by linear_combination gap
  have z' := (mul_eq_zero.mp z).resolve_left nonzero
  have image := congrArg red z'
  simpa [map_sub,map_mul,old,sub_eq_zero] using image

#print axioms expand
#print axioms equal_tangent
#print axioms mixed
#print axioms collapsed_gap
end Erdos132.FiveAdicLiftAlgebra

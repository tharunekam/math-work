import Init

namespace Erdos132.FourPointScaleAlgebra
open Lean.Grind
universe uR
variable {R : Type uR} [CommRing R]

def difference (x y a b : R) : R := (x-a)^2+(y-b)^2

theorem midpoint_defect (x y m n a b : R) :
    (x+a-2*m)^2+(y+b-2*n)^2=
      2*(difference x y m n+difference m n a b)-difference x y a b := by
  unfold difference
  grind

theorem midpoint_energy (x y m n a b f g : R)
    (first : x+a=2*m) (second : y+b=2*n) :
    difference f g x y+difference f g a b =
      2*(difference f g m n+difference x y m n) := by
  unfold difference
  have ax : a=2*m-x := by grind
  have ay : b=2*n-y := by grind
  rw [ax,ay]
  grind

/-- Determinant of twice the Gram matrix for a closest pair whose endpoints
are equidistant from each of the remaining two sites. The four arguments
are squared lengths. -/
theorem closest_pair_factor (s a b c : R) :
    (2*s)*(2*a)*(2*b)+2*(s+a-a)*(s+b-b)*(a+b-c)
      -(2*s)*(a+b-c)^2-(2*a)*(s+b-b)^2-(2*b)*(s+a-a)^2 =
    2*s*(4*a*b-(a+b-c)^2-s*c) := by grind

end Erdos132.FourPointScaleAlgebra

#print axioms Erdos132.FourPointScaleAlgebra.midpoint_defect
#print axioms Erdos132.FourPointScaleAlgebra.midpoint_energy
#print axioms Erdos132.FourPointScaleAlgebra.closest_pair_factor

import SingleDistanceCodegrees
import CapCubeArithmetic

namespace Erdos132.SingleDistanceCodegrees

open Erdos132.CircleIncidence (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

theorem absoluteCap_sq_le_cube (n : ℕ) : (absoluteCap n)^2 ≤ n^3 :=
  CapCubeArithmetic.rounded_square_le_cube n

theorem multiplicity_sq_le_cube (A : Finset Plane) (d : ℝ) :
    (pairMultiplicity A d)^2 ≤ A.card^3 :=
  (Nat.pow_le_pow_left (multiplicity_le_absoluteCap A d) 2).trans (absoluteCap_sq_le_cube A.card)

end Erdos132.SingleDistanceCodegrees
#print axioms Erdos132.SingleDistanceCodegrees.absoluteCap_sq_le_cube
#print axioms Erdos132.SingleDistanceCodegrees.multiplicity_sq_le_cube

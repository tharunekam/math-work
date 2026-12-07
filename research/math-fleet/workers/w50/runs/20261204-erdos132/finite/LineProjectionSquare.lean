import QuadraticPaletteAlgebra

namespace Erdos132.LineProjectionSquare
open Lean.Grind Erdos132.QuadraticPaletteAlgebra
universe uR
variable {R : Type uR} [CommRing R]

/-- Reconstruct a distance on the common anchor line from four known spokes. -/
theorem projection (a b u v : R × R) :
    4*distanceSq a b*distanceSq u v-
      ((distanceSq a u-distanceSq b u)-(distanceSq a v-distanceSq b v))^2=
      4*(area a b u-area a b v)^2 := by
  unfold distanceSq area
  grind

end Erdos132.LineProjectionSquare
#print axioms Erdos132.LineProjectionSquare.projection

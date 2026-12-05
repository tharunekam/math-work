import IndependentPaletteDeficit
import SingleDistanceCube

namespace Erdos132.IndependentPaletteDeficit

open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

theorem maxOmitted_le_absoluteCap (A : Finset Plane) (D : Finset ℝ) :
    maxOmitted A D ≤ SingleDistanceCodegrees.absoluteCap A.card := by
  unfold maxOmitted
  exact Finset.sup_le (fun d _ => SingleDistanceCodegrees.multiplicity_le_absoluteCap A d)

theorem maxOmitted_sq_le_cube (A : Finset Plane) (D : Finset ℝ) :
    (maxOmitted A D)^2 ≤ A.card^3 :=
  (Nat.pow_le_pow_left (maxOmitted_le_absoluteCap A D) 2).trans
    (SingleDistanceCodegrees.absoluteCap_sq_le_cube A.card)

end Erdos132.IndependentPaletteDeficit
#print axioms Erdos132.IndependentPaletteDeficit.maxOmitted_le_absoluteCap
#print axioms Erdos132.IndependentPaletteDeficit.maxOmitted_sq_le_cube

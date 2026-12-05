import OddCentralConvex
import CanonicalAltman
import CanonicalRigidity

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A centrally symmetric set of odd cardinality at least nine that is at
most two sites away from convex position has at least two rare distances. -/
theorem near_convex_odd (A C : Finset Plane) (o : Plane) (symm : SymmetricAbout A o)
    (odd : Odd A.card) (inside : C ⊆ A) (position : Erdos132.AntipodalHull.InConvexPosition C)
    (large : 9 ≤ A.card) (near : A.card ≤ C.card+2) : 2 ≤ (rareDistances A).card :=
  near_convex_odd_of_inputs OMA.canonicalAltman OMA.canonicalRigidity A C o symm odd inside position large near

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.near_convex_odd

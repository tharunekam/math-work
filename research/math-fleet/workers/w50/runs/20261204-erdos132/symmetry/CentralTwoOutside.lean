import TwoOutside
import CanonicalAltman
import CanonicalRigidity
import CentralAbout

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram Erdos132.TwoOutside
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A centrally symmetric even set still has two rare distances when removing
two sites recovers a convex configuration of size at least eight. Both removed
sites may be interior. The center is arbitrary. -/
theorem two_outside_convex (A C : Finset Plane) (o : Plane) (symm : SymmetricAbout A o)
    (m : ℕ) (num : A.card = 2*m) (inside : C ⊆ A) (convex : ConvexCore C)
    (size : 8 ≤ C.card) (cut : C.card+2 = A.card)
    {x y : Plane} (xa : x ∈ A) (ya : y ∈ A) (xc : x ∉ C) (yc : y ∉ C) (yx : y ≠ x) :
    2 ≤ (rareDistances A).card := by
  have gain := spectrum_gain OMA.canonicalAltman OMA.canonicalRigidity A C inside convex size
    xa ya xc yc yx
  apply two_rare_about A o symm m num (by omega)
  change C.card/2 + 1 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card at gain
  omega

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.two_outside_convex

import CentralNearConvex
import SmallCardinalities
import FourSiteSharpness

namespace Erdos132.CentralSaturation

open Finset Erdos132.PlanarGram Erdos132.TwoOutside
open OMA.S_erdos_132 (rareDistances)

/-- Two rare distances for centrally symmetric planar sets with a convex
core omitting at most two sites, throughout the original range of Erdős 132. -/
theorem near_convex_two_rare_of_five (A C : Finset Plane) (o : Plane) (symm : SymmetricAbout A o)
    (inside : C ⊆ A) (position : ConvexCore C) (large : 5 ≤ A.card)
    (near : A.card ≤ C.card+2) : 2 ≤ (rareDistances A).card := by
  by_cases enough : 9 ≤ A.card
  · exact near_convex_two_rare A C o symm inside position enough near
  · exact Erdos132.SmallCardinalities.five_through_eight A large (by omega)

/-- The four vertices (0,0), (2,0), (3,√3), (1,√3) are a centrally symmetric
convex counterexample one site below the lower bound. -/
theorem four_site_failure : ∃ (A : Finset Plane) (o : Plane),
    A.card = 4 ∧ SymmetricAbout A o ∧ ConvexCore A ∧ (rareDistances A).card = 1 := by
  refine ⟨Erdos132.FourSiteSharpness.sites,Erdos132.FourSiteSharpness.center,
    Erdos132.FourSiteSharpness.exact_profile.1,Erdos132.FourSiteSharpness.reflection,?_,?_⟩
  · exact Erdos132.FourSiteSharpness.convex_position
  · rw [Erdos132.FourSiteSharpness.exact_profile.2.2.2,card_singleton]

end Erdos132.CentralSaturation

#print axioms Erdos132.CentralSaturation.near_convex_two_rare_of_five

#print axioms Erdos132.CentralSaturation.four_site_failure

import CircleMomentCanonical
import FiveMain
import SixMain

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Two canonically rare distances for at least five planar sites when all
but one lie on one circle. The distinguished site can be its centre or lie
on the circle. -/
theorem circle_with_one_of_five (C : Finset Plane) (o : Plane) (r : ℝ) (positive : 0 < r)
    (shell : ∀ x ∈ C, dist x o = r) (v : Plane) (absent : v ∉ C)
    (many : 5 ≤ (insert v C).card) : 2 ≤ (rareDistances (insert v C)).card := by
  by_cases five : (insert v C).card = 5
  · exact FiveSites.two_rare_of_card_five _ five
  by_cases six : (insert v C).card = 6
  · exact SixSites.two_rare_of_card_six _ six
  have size := card_insert_of_notMem absent
  exact circle_and_one_canonical C (by omega) o r positive shell v absent

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.circle_with_one_of_five

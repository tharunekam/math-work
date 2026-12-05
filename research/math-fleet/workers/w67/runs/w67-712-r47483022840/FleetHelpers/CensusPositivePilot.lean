import FleetHelpers.CoreClassifyListed
import FleetHelpers.CensusN6E13P0
import FleetHelpers.CensusN6E14P0

namespace FleetHelpers.CensusPositivePilot
open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier

/-- Exhaustive legal links with minimum-deletion degree constraints for base 254. -/
theorem thirteenEdges (m : Nat)
    (count : (present (pairs 5).length m).length = 6)
    (legal : Legal 5 254 m) (degrees : MeetsMinimum 5 254 6 m) :
    ∃ a ∈ CensusN6E13P0.model.listed, present (pairs 5).length a = present (pairs 5).length m := by
  apply classifyListed CensusN6E13P0.model CensusN6E13P0.cuts 5 254 6
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact CensusN6E13P0.reject
  · exact count
  · exact legal
  · exact degrees

/-- Exhaustive legal links with minimum-deletion degree constraints for base 254. -/
theorem fourteenEdges (m : Nat)
    (count : (present (pairs 5).length m).length = 7)
    (legal : Legal 5 254 m) (degrees : MeetsMinimum 5 254 7 m) :
    ∃ a ∈ CensusN6E14P0.model.listed, present (pairs 5).length a = present (pairs 5).length m := by
  apply classifyListed CensusN6E14P0.model CensusN6E14P0.cuts 5 254 7
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact CensusN6E14P0.reject
  · exact count
  · exact legal
  · exact degrees

#print axioms thirteenEdges
#print axioms fourteenEdges
end FleetHelpers.CensusPositivePilot

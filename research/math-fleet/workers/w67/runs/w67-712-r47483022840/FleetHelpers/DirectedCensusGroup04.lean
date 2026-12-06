import FleetHelpers.DirectedCensusPage48
import FleetHelpers.DirectedCensusPage49
import FleetHelpers.DirectedCensusPage50
import FleetHelpers.DirectedCensusPage51
import FleetHelpers.DirectedCensusPage52
import FleetHelpers.DirectedCensusPage53
import FleetHelpers.DirectedCensusPage54
import FleetHelpers.DirectedCensusPage55
import FleetHelpers.DirectedCensusPage56
import FleetHelpers.DirectedCensusPage57
import FleetHelpers.DirectedCensusPage58
import FleetHelpers.DirectedCensusPage59

namespace FleetHelpers.DirectedCensusGroup04
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage48.cases ++ FleetHelpers.DirectedCensusPage49.cases ++ FleetHelpers.DirectedCensusPage50.cases ++ FleetHelpers.DirectedCensusPage51.cases ++ FleetHelpers.DirectedCensusPage52.cases ++ FleetHelpers.DirectedCensusPage53.cases ++ FleetHelpers.DirectedCensusPage54.cases ++ FleetHelpers.DirectedCensusPage55.cases ++ FleetHelpers.DirectedCensusPage56.cases ++ FleetHelpers.DirectedCensusPage57.cases ++ FleetHelpers.DirectedCensusPage58.cases ++ FleetHelpers.DirectedCensusPage59.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage48.all_valid (combine FleetHelpers.DirectedCensusPage49.all_valid (combine FleetHelpers.DirectedCensusPage50.all_valid (combine FleetHelpers.DirectedCensusPage51.all_valid (combine FleetHelpers.DirectedCensusPage52.all_valid (combine FleetHelpers.DirectedCensusPage53.all_valid (combine FleetHelpers.DirectedCensusPage54.all_valid (combine FleetHelpers.DirectedCensusPage55.all_valid (combine FleetHelpers.DirectedCensusPage56.all_valid (combine FleetHelpers.DirectedCensusPage57.all_valid (combine FleetHelpers.DirectedCensusPage58.all_valid (FleetHelpers.DirectedCensusPage59.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup04

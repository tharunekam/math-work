import FleetHelpers.DirectedCensusPage72
import FleetHelpers.DirectedCensusPage73
import FleetHelpers.DirectedCensusPage74
import FleetHelpers.DirectedCensusPage75
import FleetHelpers.DirectedCensusPage76
import FleetHelpers.DirectedCensusPage77
import FleetHelpers.DirectedCensusPage78
import FleetHelpers.DirectedCensusPage79
import FleetHelpers.DirectedCensusPage80
import FleetHelpers.DirectedCensusPage81
import FleetHelpers.DirectedCensusPage82
import FleetHelpers.DirectedCensusPage83

namespace FleetHelpers.DirectedCensusGroup06
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage72.cases ++ FleetHelpers.DirectedCensusPage73.cases ++ FleetHelpers.DirectedCensusPage74.cases ++ FleetHelpers.DirectedCensusPage75.cases ++ FleetHelpers.DirectedCensusPage76.cases ++ FleetHelpers.DirectedCensusPage77.cases ++ FleetHelpers.DirectedCensusPage78.cases ++ FleetHelpers.DirectedCensusPage79.cases ++ FleetHelpers.DirectedCensusPage80.cases ++ FleetHelpers.DirectedCensusPage81.cases ++ FleetHelpers.DirectedCensusPage82.cases ++ FleetHelpers.DirectedCensusPage83.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage72.all_valid (combine FleetHelpers.DirectedCensusPage73.all_valid (combine FleetHelpers.DirectedCensusPage74.all_valid (combine FleetHelpers.DirectedCensusPage75.all_valid (combine FleetHelpers.DirectedCensusPage76.all_valid (combine FleetHelpers.DirectedCensusPage77.all_valid (combine FleetHelpers.DirectedCensusPage78.all_valid (combine FleetHelpers.DirectedCensusPage79.all_valid (combine FleetHelpers.DirectedCensusPage80.all_valid (combine FleetHelpers.DirectedCensusPage81.all_valid (combine FleetHelpers.DirectedCensusPage82.all_valid (FleetHelpers.DirectedCensusPage83.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup06

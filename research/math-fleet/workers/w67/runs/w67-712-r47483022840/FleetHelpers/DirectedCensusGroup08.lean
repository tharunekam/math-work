import FleetHelpers.DirectedCensusPage96
import FleetHelpers.DirectedCensusPage97
import FleetHelpers.DirectedCensusPage98
import FleetHelpers.DirectedCensusPage99
import FleetHelpers.DirectedCensusPage100
import FleetHelpers.DirectedCensusPage101
import FleetHelpers.DirectedCensusPage102
import FleetHelpers.DirectedCensusPage103
import FleetHelpers.DirectedCensusPage104
import FleetHelpers.DirectedCensusPage105
import FleetHelpers.DirectedCensusPage106
import FleetHelpers.DirectedCensusPage107

namespace FleetHelpers.DirectedCensusGroup08
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage96.cases ++ FleetHelpers.DirectedCensusPage97.cases ++ FleetHelpers.DirectedCensusPage98.cases ++ FleetHelpers.DirectedCensusPage99.cases ++ FleetHelpers.DirectedCensusPage100.cases ++ FleetHelpers.DirectedCensusPage101.cases ++ FleetHelpers.DirectedCensusPage102.cases ++ FleetHelpers.DirectedCensusPage103.cases ++ FleetHelpers.DirectedCensusPage104.cases ++ FleetHelpers.DirectedCensusPage105.cases ++ FleetHelpers.DirectedCensusPage106.cases ++ FleetHelpers.DirectedCensusPage107.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage96.all_valid (combine FleetHelpers.DirectedCensusPage97.all_valid (combine FleetHelpers.DirectedCensusPage98.all_valid (combine FleetHelpers.DirectedCensusPage99.all_valid (combine FleetHelpers.DirectedCensusPage100.all_valid (combine FleetHelpers.DirectedCensusPage101.all_valid (combine FleetHelpers.DirectedCensusPage102.all_valid (combine FleetHelpers.DirectedCensusPage103.all_valid (combine FleetHelpers.DirectedCensusPage104.all_valid (combine FleetHelpers.DirectedCensusPage105.all_valid (combine FleetHelpers.DirectedCensusPage106.all_valid (FleetHelpers.DirectedCensusPage107.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup08

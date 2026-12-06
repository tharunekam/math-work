import FleetHelpers.DirectedCensusPage24
import FleetHelpers.DirectedCensusPage25
import FleetHelpers.DirectedCensusPage26
import FleetHelpers.DirectedCensusPage27
import FleetHelpers.DirectedCensusPage28
import FleetHelpers.DirectedCensusPage29
import FleetHelpers.DirectedCensusPage30
import FleetHelpers.DirectedCensusPage31
import FleetHelpers.DirectedCensusPage32
import FleetHelpers.DirectedCensusPage33
import FleetHelpers.DirectedCensusPage34
import FleetHelpers.DirectedCensusPage35

namespace FleetHelpers.DirectedCensusGroup02
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage24.cases ++ FleetHelpers.DirectedCensusPage25.cases ++ FleetHelpers.DirectedCensusPage26.cases ++ FleetHelpers.DirectedCensusPage27.cases ++ FleetHelpers.DirectedCensusPage28.cases ++ FleetHelpers.DirectedCensusPage29.cases ++ FleetHelpers.DirectedCensusPage30.cases ++ FleetHelpers.DirectedCensusPage31.cases ++ FleetHelpers.DirectedCensusPage32.cases ++ FleetHelpers.DirectedCensusPage33.cases ++ FleetHelpers.DirectedCensusPage34.cases ++ FleetHelpers.DirectedCensusPage35.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage24.all_valid (combine FleetHelpers.DirectedCensusPage25.all_valid (combine FleetHelpers.DirectedCensusPage26.all_valid (combine FleetHelpers.DirectedCensusPage27.all_valid (combine FleetHelpers.DirectedCensusPage28.all_valid (combine FleetHelpers.DirectedCensusPage29.all_valid (combine FleetHelpers.DirectedCensusPage30.all_valid (combine FleetHelpers.DirectedCensusPage31.all_valid (combine FleetHelpers.DirectedCensusPage32.all_valid (combine FleetHelpers.DirectedCensusPage33.all_valid (combine FleetHelpers.DirectedCensusPage34.all_valid (FleetHelpers.DirectedCensusPage35.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup02

import FleetHelpers.DirectedCensusPage12
import FleetHelpers.DirectedCensusPage13
import FleetHelpers.DirectedCensusPage14
import FleetHelpers.DirectedCensusPage15
import FleetHelpers.DirectedCensusPage16
import FleetHelpers.DirectedCensusPage17
import FleetHelpers.DirectedCensusPage18
import FleetHelpers.DirectedCensusPage19
import FleetHelpers.DirectedCensusPage20
import FleetHelpers.DirectedCensusPage21
import FleetHelpers.DirectedCensusPage22
import FleetHelpers.DirectedCensusPage23

namespace FleetHelpers.DirectedCensusGroup01
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage12.cases ++ FleetHelpers.DirectedCensusPage13.cases ++ FleetHelpers.DirectedCensusPage14.cases ++ FleetHelpers.DirectedCensusPage15.cases ++ FleetHelpers.DirectedCensusPage16.cases ++ FleetHelpers.DirectedCensusPage17.cases ++ FleetHelpers.DirectedCensusPage18.cases ++ FleetHelpers.DirectedCensusPage19.cases ++ FleetHelpers.DirectedCensusPage20.cases ++ FleetHelpers.DirectedCensusPage21.cases ++ FleetHelpers.DirectedCensusPage22.cases ++ FleetHelpers.DirectedCensusPage23.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage12.all_valid (combine FleetHelpers.DirectedCensusPage13.all_valid (combine FleetHelpers.DirectedCensusPage14.all_valid (combine FleetHelpers.DirectedCensusPage15.all_valid (combine FleetHelpers.DirectedCensusPage16.all_valid (combine FleetHelpers.DirectedCensusPage17.all_valid (combine FleetHelpers.DirectedCensusPage18.all_valid (combine FleetHelpers.DirectedCensusPage19.all_valid (combine FleetHelpers.DirectedCensusPage20.all_valid (combine FleetHelpers.DirectedCensusPage21.all_valid (combine FleetHelpers.DirectedCensusPage22.all_valid (FleetHelpers.DirectedCensusPage23.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup01

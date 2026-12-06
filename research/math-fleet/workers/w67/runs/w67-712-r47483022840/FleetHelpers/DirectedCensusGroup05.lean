import FleetHelpers.DirectedCensusPage60
import FleetHelpers.DirectedCensusPage61
import FleetHelpers.DirectedCensusPage62
import FleetHelpers.DirectedCensusPage63
import FleetHelpers.DirectedCensusPage64
import FleetHelpers.DirectedCensusPage65
import FleetHelpers.DirectedCensusPage66
import FleetHelpers.DirectedCensusPage67
import FleetHelpers.DirectedCensusPage68
import FleetHelpers.DirectedCensusPage69
import FleetHelpers.DirectedCensusPage70
import FleetHelpers.DirectedCensusPage71

namespace FleetHelpers.DirectedCensusGroup05
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage60.cases ++ FleetHelpers.DirectedCensusPage61.cases ++ FleetHelpers.DirectedCensusPage62.cases ++ FleetHelpers.DirectedCensusPage63.cases ++ FleetHelpers.DirectedCensusPage64.cases ++ FleetHelpers.DirectedCensusPage65.cases ++ FleetHelpers.DirectedCensusPage66.cases ++ FleetHelpers.DirectedCensusPage67.cases ++ FleetHelpers.DirectedCensusPage68.cases ++ FleetHelpers.DirectedCensusPage69.cases ++ FleetHelpers.DirectedCensusPage70.cases ++ FleetHelpers.DirectedCensusPage71.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage60.all_valid (combine FleetHelpers.DirectedCensusPage61.all_valid (combine FleetHelpers.DirectedCensusPage62.all_valid (combine FleetHelpers.DirectedCensusPage63.all_valid (combine FleetHelpers.DirectedCensusPage64.all_valid (combine FleetHelpers.DirectedCensusPage65.all_valid (combine FleetHelpers.DirectedCensusPage66.all_valid (combine FleetHelpers.DirectedCensusPage67.all_valid (combine FleetHelpers.DirectedCensusPage68.all_valid (combine FleetHelpers.DirectedCensusPage69.all_valid (combine FleetHelpers.DirectedCensusPage70.all_valid (FleetHelpers.DirectedCensusPage71.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup05

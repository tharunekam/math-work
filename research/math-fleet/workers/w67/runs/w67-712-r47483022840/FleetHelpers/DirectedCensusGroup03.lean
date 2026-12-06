import FleetHelpers.DirectedCensusPage36
import FleetHelpers.DirectedCensusPage37
import FleetHelpers.DirectedCensusPage38
import FleetHelpers.DirectedCensusPage39
import FleetHelpers.DirectedCensusPage40
import FleetHelpers.DirectedCensusPage41
import FleetHelpers.DirectedCensusPage42
import FleetHelpers.DirectedCensusPage43
import FleetHelpers.DirectedCensusPage44
import FleetHelpers.DirectedCensusPage45
import FleetHelpers.DirectedCensusPage46
import FleetHelpers.DirectedCensusPage47

namespace FleetHelpers.DirectedCensusGroup03
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage36.cases ++ FleetHelpers.DirectedCensusPage37.cases ++ FleetHelpers.DirectedCensusPage38.cases ++ FleetHelpers.DirectedCensusPage39.cases ++ FleetHelpers.DirectedCensusPage40.cases ++ FleetHelpers.DirectedCensusPage41.cases ++ FleetHelpers.DirectedCensusPage42.cases ++ FleetHelpers.DirectedCensusPage43.cases ++ FleetHelpers.DirectedCensusPage44.cases ++ FleetHelpers.DirectedCensusPage45.cases ++ FleetHelpers.DirectedCensusPage46.cases ++ FleetHelpers.DirectedCensusPage47.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage36.all_valid (combine FleetHelpers.DirectedCensusPage37.all_valid (combine FleetHelpers.DirectedCensusPage38.all_valid (combine FleetHelpers.DirectedCensusPage39.all_valid (combine FleetHelpers.DirectedCensusPage40.all_valid (combine FleetHelpers.DirectedCensusPage41.all_valid (combine FleetHelpers.DirectedCensusPage42.all_valid (combine FleetHelpers.DirectedCensusPage43.all_valid (combine FleetHelpers.DirectedCensusPage44.all_valid (combine FleetHelpers.DirectedCensusPage45.all_valid (combine FleetHelpers.DirectedCensusPage46.all_valid (FleetHelpers.DirectedCensusPage47.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup03

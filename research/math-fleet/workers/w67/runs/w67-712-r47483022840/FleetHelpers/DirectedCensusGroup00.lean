import FleetHelpers.DirectedCensusPage00
import FleetHelpers.DirectedCensusPage01
import FleetHelpers.DirectedCensusPage02
import FleetHelpers.DirectedCensusPage03
import FleetHelpers.DirectedCensusPage04
import FleetHelpers.DirectedCensusPage05
import FleetHelpers.DirectedCensusPage06
import FleetHelpers.DirectedCensusPage07
import FleetHelpers.DirectedCensusPage08
import FleetHelpers.DirectedCensusPage09
import FleetHelpers.DirectedCensusPage10
import FleetHelpers.DirectedCensusPage11

namespace FleetHelpers.DirectedCensusGroup00
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage00.cases ++ FleetHelpers.DirectedCensusPage01.cases ++ FleetHelpers.DirectedCensusPage02.cases ++ FleetHelpers.DirectedCensusPage03.cases ++ FleetHelpers.DirectedCensusPage04.cases ++ FleetHelpers.DirectedCensusPage05.cases ++ FleetHelpers.DirectedCensusPage06.cases ++ FleetHelpers.DirectedCensusPage07.cases ++ FleetHelpers.DirectedCensusPage08.cases ++ FleetHelpers.DirectedCensusPage09.cases ++ FleetHelpers.DirectedCensusPage10.cases ++ FleetHelpers.DirectedCensusPage11.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage00.all_valid (combine FleetHelpers.DirectedCensusPage01.all_valid (combine FleetHelpers.DirectedCensusPage02.all_valid (combine FleetHelpers.DirectedCensusPage03.all_valid (combine FleetHelpers.DirectedCensusPage04.all_valid (combine FleetHelpers.DirectedCensusPage05.all_valid (combine FleetHelpers.DirectedCensusPage06.all_valid (combine FleetHelpers.DirectedCensusPage07.all_valid (combine FleetHelpers.DirectedCensusPage08.all_valid (combine FleetHelpers.DirectedCensusPage09.all_valid (combine FleetHelpers.DirectedCensusPage10.all_valid (FleetHelpers.DirectedCensusPage11.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup00

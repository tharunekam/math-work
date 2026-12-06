import FleetHelpers.DirectedCensusPage108
import FleetHelpers.DirectedCensusPage109
import FleetHelpers.DirectedCensusPage110
import FleetHelpers.DirectedCensusPage111
import FleetHelpers.DirectedCensusPage112
import FleetHelpers.DirectedCensusPage113
import FleetHelpers.DirectedCensusPage114
import FleetHelpers.DirectedCensusPage115
import FleetHelpers.DirectedCensusPage116
import FleetHelpers.DirectedCensusPage117
import FleetHelpers.DirectedCensusPage118
import FleetHelpers.DirectedCensusPage119

namespace FleetHelpers.DirectedCensusGroup09
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage108.cases ++ FleetHelpers.DirectedCensusPage109.cases ++ FleetHelpers.DirectedCensusPage110.cases ++ FleetHelpers.DirectedCensusPage111.cases ++ FleetHelpers.DirectedCensusPage112.cases ++ FleetHelpers.DirectedCensusPage113.cases ++ FleetHelpers.DirectedCensusPage114.cases ++ FleetHelpers.DirectedCensusPage115.cases ++ FleetHelpers.DirectedCensusPage116.cases ++ FleetHelpers.DirectedCensusPage117.cases ++ FleetHelpers.DirectedCensusPage118.cases ++ FleetHelpers.DirectedCensusPage119.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage108.all_valid (combine FleetHelpers.DirectedCensusPage109.all_valid (combine FleetHelpers.DirectedCensusPage110.all_valid (combine FleetHelpers.DirectedCensusPage111.all_valid (combine FleetHelpers.DirectedCensusPage112.all_valid (combine FleetHelpers.DirectedCensusPage113.all_valid (combine FleetHelpers.DirectedCensusPage114.all_valid (combine FleetHelpers.DirectedCensusPage115.all_valid (combine FleetHelpers.DirectedCensusPage116.all_valid (combine FleetHelpers.DirectedCensusPage117.all_valid (combine FleetHelpers.DirectedCensusPage118.all_valid (FleetHelpers.DirectedCensusPage119.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup09

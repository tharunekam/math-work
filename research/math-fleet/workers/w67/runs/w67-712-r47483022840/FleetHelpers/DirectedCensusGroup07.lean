import FleetHelpers.DirectedCensusPage84
import FleetHelpers.DirectedCensusPage85
import FleetHelpers.DirectedCensusPage86
import FleetHelpers.DirectedCensusPage87
import FleetHelpers.DirectedCensusPage88
import FleetHelpers.DirectedCensusPage89
import FleetHelpers.DirectedCensusPage90
import FleetHelpers.DirectedCensusPage91
import FleetHelpers.DirectedCensusPage92
import FleetHelpers.DirectedCensusPage93
import FleetHelpers.DirectedCensusPage94
import FleetHelpers.DirectedCensusPage95

namespace FleetHelpers.DirectedCensusGroup07
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage84.cases ++ FleetHelpers.DirectedCensusPage85.cases ++ FleetHelpers.DirectedCensusPage86.cases ++ FleetHelpers.DirectedCensusPage87.cases ++ FleetHelpers.DirectedCensusPage88.cases ++ FleetHelpers.DirectedCensusPage89.cases ++ FleetHelpers.DirectedCensusPage90.cases ++ FleetHelpers.DirectedCensusPage91.cases ++ FleetHelpers.DirectedCensusPage92.cases ++ FleetHelpers.DirectedCensusPage93.cases ++ FleetHelpers.DirectedCensusPage94.cases ++ FleetHelpers.DirectedCensusPage95.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage84.all_valid (combine FleetHelpers.DirectedCensusPage85.all_valid (combine FleetHelpers.DirectedCensusPage86.all_valid (combine FleetHelpers.DirectedCensusPage87.all_valid (combine FleetHelpers.DirectedCensusPage88.all_valid (combine FleetHelpers.DirectedCensusPage89.all_valid (combine FleetHelpers.DirectedCensusPage90.all_valid (combine FleetHelpers.DirectedCensusPage91.all_valid (combine FleetHelpers.DirectedCensusPage92.all_valid (combine FleetHelpers.DirectedCensusPage93.all_valid (combine FleetHelpers.DirectedCensusPage94.all_valid (FleetHelpers.DirectedCensusPage95.all_valid)))))))))))
end FleetHelpers.DirectedCensusGroup07

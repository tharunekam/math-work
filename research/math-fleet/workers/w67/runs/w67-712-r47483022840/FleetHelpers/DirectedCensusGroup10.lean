import FleetHelpers.DirectedCensusPage120
import FleetHelpers.DirectedCensusPage121

namespace FleetHelpers.DirectedCensusGroup10
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusPage120.cases ++ FleetHelpers.DirectedCensusPage121.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusPage120.all_valid (FleetHelpers.DirectedCensusPage121.all_valid)
end FleetHelpers.DirectedCensusGroup10

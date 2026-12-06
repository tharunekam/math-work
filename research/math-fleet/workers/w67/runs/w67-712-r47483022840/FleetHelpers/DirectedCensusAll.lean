import FleetHelpers.DirectedCensusGroup00
import FleetHelpers.DirectedCensusGroup01
import FleetHelpers.DirectedCensusGroup02
import FleetHelpers.DirectedCensusGroup03
import FleetHelpers.DirectedCensusGroup04
import FleetHelpers.DirectedCensusGroup05
import FleetHelpers.DirectedCensusGroup06
import FleetHelpers.DirectedCensusGroup07
import FleetHelpers.DirectedCensusGroup08
import FleetHelpers.DirectedCensusGroup09
import FleetHelpers.DirectedCensusGroup10

namespace FleetHelpers.DirectedCensusAll
open FleetHelpers.DirectedCensusData
def cases : List Case := FleetHelpers.DirectedCensusGroup00.cases ++ FleetHelpers.DirectedCensusGroup01.cases ++ FleetHelpers.DirectedCensusGroup02.cases ++ FleetHelpers.DirectedCensusGroup03.cases ++ FleetHelpers.DirectedCensusGroup04.cases ++ FleetHelpers.DirectedCensusGroup05.cases ++ FleetHelpers.DirectedCensusGroup06.cases ++ FleetHelpers.DirectedCensusGroup07.cases ++ FleetHelpers.DirectedCensusGroup08.cases ++ FleetHelpers.DirectedCensusGroup09.cases ++ FleetHelpers.DirectedCensusGroup10.cases
theorem all_valid : ∀ s∈cases,s.Full := combine FleetHelpers.DirectedCensusGroup00.all_valid (combine FleetHelpers.DirectedCensusGroup01.all_valid (combine FleetHelpers.DirectedCensusGroup02.all_valid (combine FleetHelpers.DirectedCensusGroup03.all_valid (combine FleetHelpers.DirectedCensusGroup04.all_valid (combine FleetHelpers.DirectedCensusGroup05.all_valid (combine FleetHelpers.DirectedCensusGroup06.all_valid (combine FleetHelpers.DirectedCensusGroup07.all_valid (combine FleetHelpers.DirectedCensusGroup08.all_valid (combine FleetHelpers.DirectedCensusGroup09.all_valid (FleetHelpers.DirectedCensusGroup10.all_valid))))))))))
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem ordinary_indices : cases.map Case.number=List.range 1461 := by decide +kernel
theorem number_of_assignments : (cases.map fun s=>s.assignments.length).sum=10266 := by decide +kernel

theorem all_orientations (s : Case) (hs : s∈cases) (r : V→Finset V)
    (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → s.ordinary i j k=false)
    (enough : 97≤FleetHelpers.DirectedRowCensus.score s.order r) : s.order.map r∈s.roster :=
  s.covers (all_valid s hs).1 r asym free enough

theorem every_witness (s : Case) (hs : s∈cases) (w : List ℕ) (hw : w∈s.assignments) :
    s.Witness w := s.witness_valid (all_valid s hs) w hw

end FleetHelpers.DirectedCensusAll

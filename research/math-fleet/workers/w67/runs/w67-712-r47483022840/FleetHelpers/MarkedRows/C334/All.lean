prelude
import FleetHelpers.MarkedRows.C334.Row00
import FleetHelpers.MarkedRows.C334.Row01
import FleetHelpers.MarkedRows.C334.Row02
import FleetHelpers.MarkedRows.C334.Row03
import FleetHelpers.MarkedRows.C334.Row04
import FleetHelpers.MarkedRows.C334.Row05
import FleetHelpers.MarkedRows.C334.Row06
import FleetHelpers.MarkedRows.C334.Row07
import FleetHelpers.MarkedRows.C334.Row08
import FleetHelpers.MarkedRows.C334.Row09
import FleetHelpers.MarkedRows.C334.Row10
import FleetHelpers.MarkedRows.C334.Row11
import FleetHelpers.MarkedRows.C334.Row12
import FleetHelpers.MarkedRows.C334.Row13
import FleetHelpers.MarkedRows.C334.Row14
import FleetHelpers.MarkedRows.C334.Row15

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem checked : certified family 334 7 := by
  refine ⟨properties, ?_⟩
  have labels : List.range family.order = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
  rw [labels]
  simp only [sumRows,row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15]
  all_goals decide
end
end FleetHelpers.MarkedRows.C334

#print axioms FleetHelpers.MarkedRows.C334.checked

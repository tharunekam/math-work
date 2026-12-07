module
prelude
public import ShiftTable
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SunA154258.ConsecutiveShifts.Graph
open SunA154258.ConsecutiveShifts.Machine
private theorem literal0 : checkRow 84710016 44412469653323 46145139940535 = true := by decide +kernel

theorem first_verified_edge_pair : tested 0 = true := by
  apply tested_of_row 0 84710016 1 2 44412469653323 46145139940535
  · rfl
  · rfl
  · rfl
  · exact literal0


#print axioms first_verified_edge_pair
end SunA154258.ConsecutiveShifts.Graph

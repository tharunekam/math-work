module
public import JoinedNumericCore

@[expose] public section

namespace W844StandaloneJoinedRow
open W844MiddleSlice4_1.Joined

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def certified : PLift (run 32768 2 983040 = (-7005722071 : Int)) :=
  ⟨by decide +kernel⟩

theorem original_row : run 32768 2 983040 = (-7005722071 : Int) := certified.down

end W844StandaloneJoinedRow

#print axioms W844StandaloneJoinedRow.original_row

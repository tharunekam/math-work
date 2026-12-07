import DegreeBoards
import PackedDegrees

namespace W402.BoardSample.Direct

def degrees (bits width v : Nat) : Nat :=
  W402.PackedDegrees.tally (fun i => bits.testBit (22*v+i)) width

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem measured : W402.BoardSample.total degrees = 2857541 := by
  decide +kernel

end W402.BoardSample.Direct

#print axioms W402.BoardSample.Direct.measured

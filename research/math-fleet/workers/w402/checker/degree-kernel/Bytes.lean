import DegreeBoards
import PackedDegrees

namespace W402.BoardSample.Bytes

def degrees (bits width v : Nat) : Nat :=
  W402.PackedDegrees.countBelow (bits >>> (22*v)) width

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem measured : W402.BoardSample.total degrees = 2857541 := by
  decide +kernel

end W402.BoardSample.Bytes

#print axioms W402.BoardSample.Bytes.measured

import DegreeBoards
import ParallelDegrees

namespace W402.BoardSample.Columns

def degrees (bits width : Nat) : Nat → Nat :=
  let packed := W402.ParallelDegrees.counts bits width
  fun v => W402.ParallelDegrees.slot packed v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem measured : W402.BoardSample.total degrees = 2857541 := by
  decide +kernel

end W402.BoardSample.Columns

#print axioms W402.BoardSample.Columns.measured

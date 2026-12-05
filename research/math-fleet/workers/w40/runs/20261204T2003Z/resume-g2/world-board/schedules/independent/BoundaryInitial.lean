import GlobalInitial
import WaveBoundary0

namespace W40BoundarySource
set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem exact_start : W40TrieGlobalInitial.normalized.val = WaveBoundary0.board := by rfl

set_option maxRecDepth 131072 in
theorem good (v : Nat → Bool) (row : Nat) (fits : W40SharedWorlds.AllFit v row 0 W40Joint.members) :
    W40PackedBoard.Good v row WaveBoundary0.board := by
  rw [← exact_start]
  exact W40TrieGlobalInitial.good v row fits
end W40BoundarySource
#print axioms W40BoundarySource.exact_start
#print axioms W40BoundarySource.good

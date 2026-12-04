import PCase39Defs

open W40PackedBoardCase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checkedCases : (W40PackedBoard.check tree formula 1040 17 = true) ∧ (W40PackedBoard.check tree formula 1040 18 = true) ∧ (W40PackedBoard.check tree formula 1040 19 = true) ∧ (W40PackedBoard.check tree formula 1040 20 = true) := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

#print axioms checkedCases

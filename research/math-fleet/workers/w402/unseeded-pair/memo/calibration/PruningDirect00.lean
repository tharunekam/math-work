import PruningRows

/-! One complete measured prune operation from the exact graph certificate. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace W402.PruningCalibration.PruningDirect00

noncomputable def row (vertex : Nat) : Nat :=
  0x80002000030000150000610002180002a0000322001050040808001110000520016080081100028400204800422000c04000c10000c00000c >>> (22 * vertex)

theorem checked :
    W402.EndpointMasks.pruneCycles
      (W402.PruningRows.original 21 row) 18 1581376 = 0 := by
  decide +kernel

end W402.PruningCalibration.PruningDirect00

#print axioms W402.PruningCalibration.PruningDirect00.checked

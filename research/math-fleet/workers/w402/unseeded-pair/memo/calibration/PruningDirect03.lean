import PruningRows

/-! One complete measured prune operation from the exact graph certificate. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace W402.PruningCalibration.PruningDirect03

noncomputable def row (vertex : Nat) : Nat :=
  0x40000100001900000424006080000010000040006080024a00c804001090000520202080050100c20400c00800c02000c04000c10000c00000c >>> (22 * vertex)

theorem checked :
    W402.EndpointMasks.pruneCycles
      (W402.PruningRows.original 21 row) 14 1874176 = 32768 := by
  decide +kernel

end W402.PruningCalibration.PruningDirect03

#print axioms W402.PruningCalibration.PruningDirect03.checked

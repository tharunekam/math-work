import PruningRows

/-! One complete measured prune operation from the exact graph certificate. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace W402.PruningCalibration.PruningDirect02

noncomputable def row (vertex : Nat) : Nat :=
  0x40000100001840000020000080001108048020006400025000c880009200003200030c0000d00001840300600002a0000c4000430000500000c >>> (22 * vertex)

theorem checked :
    W402.EndpointMasks.pruneCycles
      (W402.PruningRows.original 21 row) 16 1967392 = 131072 := by
  decide +kernel

end W402.PruningCalibration.PruningDirect02

#print axioms W402.PruningCalibration.PruningDirect02.checked

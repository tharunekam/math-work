import PruningRows

/-! One complete measured prune operation from the exact graph certificate. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace W402.PruningCalibration.PruningDirect01

noncomputable def row (vertex : Nat) : Nat :=
  0x100000c00002800032000184000190000188400050800222001104002810004420002880005100408400c00800c02000c04000c10000c00000c >>> (22 * vertex)

theorem checked :
    W402.EndpointMasks.pruneCycles
      (W402.PruningRows.original 21 row) 18 1603456 = 1048576 := by
  decide +kernel

end W402.PruningCalibration.PruningDirect01

#print axioms W402.PruningCalibration.PruningDirect01.checked

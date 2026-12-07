import RankedDistanceNine

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
namespace W402.RankedDistanceNine

/-- All 459 singleton-subset cases consume exactly the 1,491 packed bits. -/
theorem checked : W402.RankedRuntime.replay 6 9 byte = some 1491 := by
  decide +kernel

#print axioms checked
end W402.RankedDistanceNine

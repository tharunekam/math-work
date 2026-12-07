import GeneratedPhysical23

namespace OMA.Erdos142GeneratedCapacity.Erdos142Interval90.PhysicalScore
set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-- Include both sides of the first page boundary, three extremal words, and the full mask. -/
def samples : List (Nat × Nat) :=
  [(0,0),(1,1),(15,3),(1023,8),(1024,1),(6003255,14),(8386303,13),(8388573,13),(8388607,14)]

theorem pilot : samples.all (fun p => decide (cap23 p.1 = p.2)) = true := by decide +kernel

#print axioms pilot
end OMA.Erdos142GeneratedCapacity.Erdos142Interval90.PhysicalScore

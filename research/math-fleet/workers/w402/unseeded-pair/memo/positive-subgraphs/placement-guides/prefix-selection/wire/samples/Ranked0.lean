import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked0 : pruneRanks row0 6 9 ⟨20, 1048576⟩ [] 265984 = 265984 := by decide +kernel

#print axioms Ranked0
end W402.GuideSamples

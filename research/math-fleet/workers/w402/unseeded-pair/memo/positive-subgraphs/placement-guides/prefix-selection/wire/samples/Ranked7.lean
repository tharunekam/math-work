import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked7 : pruneRanks row7 6 9 ⟨12, 4096⟩ [3] 256 = 0 := by decide +kernel

#print axioms Ranked7
end W402.GuideSamples

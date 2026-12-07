import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked5 : pruneRanks row5 6 9 ⟨13, 8192⟩ [3, 12] 4352 = 0 := by decide +kernel

#print axioms Ranked5
end W402.GuideSamples

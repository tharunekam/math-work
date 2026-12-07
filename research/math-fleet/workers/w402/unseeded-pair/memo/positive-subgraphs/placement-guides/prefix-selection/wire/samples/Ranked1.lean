import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked1 : pruneRanks row1 6 9 ⟨18, 262144⟩ [3] 560256 = 557184 := by decide +kernel

#print axioms Ranked1
end W402.GuideSamples

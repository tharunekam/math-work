import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked3 : pruneRanks row3 6 9 ⟨7, 128⟩ [3, 13, 14] 1163328 = 16448 := by decide +kernel

#print axioms Ranked3
end W402.GuideSamples

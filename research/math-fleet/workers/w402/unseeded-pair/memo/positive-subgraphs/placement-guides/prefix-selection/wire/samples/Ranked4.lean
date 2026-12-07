import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked4 : pruneRanks row4 6 9 ⟨7, 128⟩ [5, 7] 576 = 0 := by decide +kernel

#print axioms Ranked4
end W402.GuideSamples

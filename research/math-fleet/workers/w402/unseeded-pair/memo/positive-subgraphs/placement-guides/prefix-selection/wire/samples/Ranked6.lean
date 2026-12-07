import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked6 : pruneRanks row6 6 9 ⟨15, 32768⟩ [8] 12320 = 32 := by decide +kernel

#print axioms Ranked6
end W402.GuideSamples

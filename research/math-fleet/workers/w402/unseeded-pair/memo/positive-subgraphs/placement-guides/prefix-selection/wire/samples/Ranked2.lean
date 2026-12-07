import GuideExamples
import RankedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ranked2 : pruneRanks row2 6 9 ⟨12, 4096⟩ [13] 583936 = 8448 := by decide +kernel

#print axioms Ranked2
end W402.GuideSamples

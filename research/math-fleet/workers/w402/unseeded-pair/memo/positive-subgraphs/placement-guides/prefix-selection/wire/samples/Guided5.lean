import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided5 : pruneFifteen 67 row5 13 8192 4352 = 0 := by decide +kernel

#print axioms Guided5
end W402.GuideSamples

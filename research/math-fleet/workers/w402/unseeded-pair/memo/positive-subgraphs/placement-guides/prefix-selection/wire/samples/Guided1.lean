import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided1 : pruneFifteen 5 row1 18 262144 560256 = 557184 := by decide +kernel

#print axioms Guided1
end W402.GuideSamples

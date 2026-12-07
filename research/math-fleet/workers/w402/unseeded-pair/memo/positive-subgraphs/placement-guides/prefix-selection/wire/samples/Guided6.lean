import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided6 : pruneFifteen 5 row6 15 32768 12320 = 32 := by decide +kernel

#print axioms Guided6
end W402.GuideSamples

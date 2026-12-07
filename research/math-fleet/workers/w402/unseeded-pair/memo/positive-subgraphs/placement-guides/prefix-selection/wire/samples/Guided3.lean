import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided3 : pruneFifteen 41 row3 7 128 1163328 = 16448 := by decide +kernel

#print axioms Guided3
end W402.GuideSamples

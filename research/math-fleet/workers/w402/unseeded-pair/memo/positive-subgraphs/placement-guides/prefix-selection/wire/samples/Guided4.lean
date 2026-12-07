import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided4 : pruneFifteen 193 row4 7 128 576 = 0 := by decide +kernel

#print axioms Guided4
end W402.GuideSamples

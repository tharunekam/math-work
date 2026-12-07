import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided7 : pruneFifteen 2049 row7 12 4096 256 = 0 := by decide +kernel

#print axioms Guided7
end W402.GuideSamples

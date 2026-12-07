import GuideExamples
import GuidedPruning

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Guided2 : pruneFifteen 3 row2 12 4096 583936 = 8448 := by decide +kernel

#print axioms Guided2
end W402.GuideSamples

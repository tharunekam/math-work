import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original5 : pruneRows row5 15 13 8192 4352 = 0 := by decide +kernel

#print axioms Original5
end W402.GuideSamples

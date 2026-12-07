import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original4 : pruneRows row4 15 7 128 576 = 0 := by decide +kernel

#print axioms Original4
end W402.GuideSamples

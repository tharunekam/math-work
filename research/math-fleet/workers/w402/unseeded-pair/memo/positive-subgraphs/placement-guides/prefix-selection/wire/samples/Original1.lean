import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original1 : pruneRows row1 15 18 262144 560256 = 557184 := by decide +kernel

#print axioms Original1
end W402.GuideSamples

import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original7 : pruneRows row7 15 12 4096 256 = 0 := by decide +kernel

#print axioms Original7
end W402.GuideSamples

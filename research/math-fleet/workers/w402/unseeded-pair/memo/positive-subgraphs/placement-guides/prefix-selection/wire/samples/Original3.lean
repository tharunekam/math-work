import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original3 : pruneRows row3 15 7 128 1163328 = 16448 := by decide +kernel

#print axioms Original3
end W402.GuideSamples

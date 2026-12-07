import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original0 : pruneRows row0 15 20 1048576 265984 = 265984 := by decide +kernel

#print axioms Original0
end W402.GuideSamples

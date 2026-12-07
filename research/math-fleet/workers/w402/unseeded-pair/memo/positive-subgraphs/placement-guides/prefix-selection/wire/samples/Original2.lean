import GuideExamples

namespace W402.GuideSamples
open W402.EndpointMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Original2 : pruneRows row2 15 12 4096 583936 = 8448 := by decide +kernel

#print axioms Original2
end W402.GuideSamples

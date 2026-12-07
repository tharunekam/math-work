import CompactSpokeCore

namespace Erdos132.CompactSpokePages
open CompactSpokeChart
set_option maxRecDepth 500000
set_option maxHeartbeats 0

def r7_1051_0_0_8 : CompactSpokeChart.Claim := .fourth [] 4
theorem r7_1051_0_0_8_checked : CompactSpokeChart.checkedClaim 7 1051 217 [1,1,1,1,1,1,1] 3 0 0 r7_1051_0_0_8=true := by decide +kernel

end Erdos132.CompactSpokePages
#print axioms Erdos132.CompactSpokePages.r7_1051_0_0_8_checked

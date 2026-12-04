import RankPacking
/-! Bounded, source-derived rank pilot: V9Eight. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.RankPilot.V9Eight
open SevenHigh.RankPacking
def decoded := decode 16 64 [4831, 2143, 991, 151, 67, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 4832 61092
theorem consumed : decoded.2 = 1 := by decide +kernel
theorem exactTrace : traceTree 64 decoded.1 = [(9151, 146416, [7927, 8191]), (9661, 154576, [8191, 9151]), (9661, 154576, [9151]), (16381, 262096, [9661]), (9662, 154592, []), (9152, 146432, []), (9661, 154576, [9151]), (9152, 146432, [])] := by decide +kernel
theorem checked : SevenHighStrong.sharpCheck [] 64 [4831, 2143, 991, 151, 67, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 4832 decoded.1 = true := by decide +kernel
end SevenHigh.RankPilot.V9Eight
#print axioms SevenHigh.RankPilot.V9Eight.consumed
#print axioms SevenHigh.RankPilot.V9Eight.exactTrace
#print axioms SevenHigh.RankPilot.V9Eight.checked

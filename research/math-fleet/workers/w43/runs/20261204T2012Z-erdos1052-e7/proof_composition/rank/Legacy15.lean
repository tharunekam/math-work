import RankPacking
/-! Bounded, source-derived rank pilot: Legacy15. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.RankPilot.Legacy15
open SevenHigh.RankPacking
def decoded := decode 4 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934 1028502674
theorem consumed : decoded.2 = 1 := by decide +kernel
theorem exactTrace : traceTree 64 decoded.1 = [(63463, 253852, [10333]), (524287, 2097148, [63463, 131071]), (2289247, 9156988, [524287, 572311]), (16777183, 67108732, [1048573, 2289247]), (67108862, 268435448, [21161983]), (21161984, 84647936, []), (16777183, 67108732, [4578493]), (16777183, 67108732, []), (9157528, 36630112, [1144621]), (21161983, 84647932, []), (1015423, 4061692, [524287, 572311]), (1015423, 4061692, [572311]), (1048573, 4194292, [1015423]), (1015424, 4061696, []), (572312, 2289248, [])] := by decide +kernel
theorem checked : SevenHighStrong.sharpCheck [] 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934 decoded.1 = true := by decide +kernel
end SevenHigh.RankPilot.Legacy15
#print axioms SevenHigh.RankPilot.Legacy15.consumed
#print axioms SevenHigh.RankPilot.Legacy15.exactTrace
#print axioms SevenHigh.RankPilot.Legacy15.checked

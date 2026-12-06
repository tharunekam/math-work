import W390FlagPenaltyOrder

namespace W390FlagPenalty

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_87 : rowOK 87 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_119 : rowOK 119 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_237 : rowOK 237 = true := by decide +kernel

end W390FlagPenalty

import W390FlagPenaltyOrder

namespace W390FlagPenalty

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_86 : rowOK 86 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_223 : rowOK 223 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_254 : rowOK 254 = true := by decide +kernel

end W390FlagPenalty

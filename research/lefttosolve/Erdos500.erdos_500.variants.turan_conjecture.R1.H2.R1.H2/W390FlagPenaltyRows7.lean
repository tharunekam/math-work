import W390FlagPenaltyOrder

namespace W390FlagPenalty

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_75 : rowOK 75 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_95 : rowOK 95 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_116 : rowOK 116 = true := by decide +kernel

end W390FlagPenalty

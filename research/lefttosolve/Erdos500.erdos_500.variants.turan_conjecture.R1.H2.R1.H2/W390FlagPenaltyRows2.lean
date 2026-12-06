import W390FlagPenaltyOrder

namespace W390FlagPenalty

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_76 : rowOK 76 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_507 : rowOK 507 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_511 : rowOK 511 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_1023 : rowOK 1023 = true := by decide +kernel

end W390FlagPenalty

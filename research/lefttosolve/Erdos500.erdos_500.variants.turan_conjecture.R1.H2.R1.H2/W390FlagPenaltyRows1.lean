import W390FlagPenaltyOrder

namespace W390FlagPenalty

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem high_77 : rowOK 77 = true := by decide +kernel

end W390FlagPenalty

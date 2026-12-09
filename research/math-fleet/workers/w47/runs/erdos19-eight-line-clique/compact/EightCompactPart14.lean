import EightCompactSearch

namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check56 : (shard 56).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact

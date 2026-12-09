import EightCompactSearch

namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check0 : (shard 0).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check1 : (shard 1).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check2 : (shard 2).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check3 : (shard 3).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact

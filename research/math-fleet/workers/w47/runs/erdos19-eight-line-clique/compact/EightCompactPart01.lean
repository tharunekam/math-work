import EightCompactSearch

namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check4 : (shard 4).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check5 : (shard 5).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check6 : (shard 6).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check7 : (shard 7).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact

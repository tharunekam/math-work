import EightCompactSearch

namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check12 : (shard 12).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check13 : (shard 13).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check14 : (shard 14).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check15 : (shard 15).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact

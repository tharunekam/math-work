import EightCompactSearch

namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check32 : (shard 32).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check33 : (shard 33).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check34 : (shard 34).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check35 : (shard 35).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact

module
prelude
public import FrontierCachedSearch

@[expose] public section
namespace Erdos41.FrontierCachedBench
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 131072

def root : List Nat := [1566,1297,1007,769,546,393,300,126,83,38,26,4,1,0]

/-- Replay all 1,419 exact states at the strict rank-twenty optimum as one
checked bitset computation from the prescribed prefix. -/
theorem rank20 : FrontierCachedSearch.run 8550 (fun i => (7330*i^3-1)/6859) 6 14 root=true := by
  decide +kernel

end Erdos41.FrontierCachedBench
#print axioms Erdos41.FrontierCachedBench.rank20

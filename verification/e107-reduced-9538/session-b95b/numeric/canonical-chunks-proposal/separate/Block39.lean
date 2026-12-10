import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b39 : K 26635 9400 105 83 (F 7) := certify (by decide +kernel)
#print axioms b39
end OMA.E107CompactProof

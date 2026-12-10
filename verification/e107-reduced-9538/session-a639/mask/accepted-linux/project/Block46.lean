import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b46 : K 26845 9534 0 0 (F 14) := certify (by decide +kernel)
#print axioms b46
end OMA.E107CompactProof

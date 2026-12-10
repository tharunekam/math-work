import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b48 : K 26845 9534 4 4 Z := certify (by decide +kernel)
#print axioms b48
end OMA.E107CompactProof

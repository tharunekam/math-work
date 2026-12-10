import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b6 : K 16100 3284 840 224 (Q 6) := certify (by decide +kernel)
#print axioms b6
end OMA.E107CompactProof

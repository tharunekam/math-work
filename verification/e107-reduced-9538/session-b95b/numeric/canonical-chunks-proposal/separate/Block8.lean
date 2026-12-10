import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b8 : K 17500 3651 350 110 (Q 8) := certify (by decide +kernel)
#print axioms b8
end OMA.E107CompactProof

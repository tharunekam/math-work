import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b0 : K 0 0 4550 562 (Q 0) := certify (by decide +kernel)
#print axioms b0
end OMA.E107CompactProof

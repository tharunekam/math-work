import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b7 : K 16940 3508 560 143 (Q 7) := certify (by decide +kernel)
#print axioms b7
end OMA.E107CompactProof

import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b17 : K 19292 4528 884 557 (C 1) := certify (by decide +kernel)
#print axioms b17
end OMA.E107CompactProof

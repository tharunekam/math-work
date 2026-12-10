import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b35 : K 25360 8474 495 404 (F 3) := certify (by decide +kernel)
#print axioms b35
end OMA.E107CompactProof

import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b43 : K 26842 9534 3 0 (F 11) := certify (by decide +kernel)
#print axioms b43
end OMA.E107CompactProof

import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b40 : K 26740 9483 60 15 (F 8) := certify (by decide +kernel)
#print axioms b40
end OMA.E107CompactProof

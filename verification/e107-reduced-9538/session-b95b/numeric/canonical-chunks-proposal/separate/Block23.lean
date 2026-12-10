import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b23 : K 22386 6779 154 87 (C 7) := certify (by decide +kernel)
#print axioms b23
end OMA.E107CompactProof

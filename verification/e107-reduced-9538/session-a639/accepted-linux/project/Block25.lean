import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b25 : K 22640 6937 60 47 (C 9) := certify (by decide +kernel)
#print axioms b25
end OMA.E107CompactProof

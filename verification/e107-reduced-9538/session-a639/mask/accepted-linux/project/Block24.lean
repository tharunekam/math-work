import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b24 : K 22540 6866 100 71 (C 8) := certify (by decide +kernel)
#print axioms b24
end OMA.E107CompactProof

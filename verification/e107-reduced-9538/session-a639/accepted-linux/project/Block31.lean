import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b31 : K 22750 7010 0 0 (C 15) := certify (by decide +kernel)
#print axioms b31
end OMA.E107CompactProof

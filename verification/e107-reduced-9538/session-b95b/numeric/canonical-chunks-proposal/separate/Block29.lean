import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b29 : K 22750 7010 0 0 (C 13) := certify (by decide +kernel)
#print axioms b29
end OMA.E107CompactProof

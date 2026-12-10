import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b32 : K 22750 7010 1092 546 (F 0) := certify (by decide +kernel)
#print axioms b32
end OMA.E107CompactProof

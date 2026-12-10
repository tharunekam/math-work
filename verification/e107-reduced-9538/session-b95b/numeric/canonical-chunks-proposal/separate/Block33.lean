import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b33 : K 23842 7556 858 484 (F 1) := certify (by decide +kernel)
#print axioms b33
end OMA.E107CompactProof

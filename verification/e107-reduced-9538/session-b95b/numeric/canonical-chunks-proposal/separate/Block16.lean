import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b16 : K 18200 3909 1092 619 (C 0) := certify (by decide +kernel)
#print axioms b16
end OMA.E107CompactProof

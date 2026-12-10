import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b15 : K 18200 3909 0 0 (Q 15) := certify (by decide +kernel)
#print axioms b15
end OMA.E107CompactProof

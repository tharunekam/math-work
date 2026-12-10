import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b5 : K 14900 2906 1200 378 (Q 5) := certify (by decide +kernel)
#print axioms b5
end OMA.E107CompactProof

import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b4 : K 13250 2439 1650 467 (Q 4) := certify (by decide +kernel)
#print axioms b4
end OMA.E107CompactProof

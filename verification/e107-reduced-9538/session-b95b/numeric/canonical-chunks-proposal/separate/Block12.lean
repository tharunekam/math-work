import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b12 : K 18190 3904 10 5 (Q 12) := certify (by decide +kernel)
#print axioms b12
end OMA.E107CompactProof

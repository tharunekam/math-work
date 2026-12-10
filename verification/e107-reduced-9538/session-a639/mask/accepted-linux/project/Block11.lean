import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b11 : K 18150 3887 40 17 (Q 11) := certify (by decide +kernel)
#print axioms b11
end OMA.E107CompactProof

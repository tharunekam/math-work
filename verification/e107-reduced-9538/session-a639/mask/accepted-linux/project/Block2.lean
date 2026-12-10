import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b2 : K 8190 1170 2860 675 (Q 2) := certify (by decide +kernel)
#print axioms b2
end OMA.E107CompactProof

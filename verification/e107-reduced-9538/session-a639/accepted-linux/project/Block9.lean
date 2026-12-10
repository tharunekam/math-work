import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b9 : K 17850 3761 200 79 (Q 9) := certify (by decide +kernel)
#print axioms b9
end OMA.E107CompactProof

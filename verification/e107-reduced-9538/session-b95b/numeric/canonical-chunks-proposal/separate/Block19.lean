import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b19 : K 20880 5587 550 445 (C 3) := certify (by decide +kernel)
#print axioms b19
end OMA.E107CompactProof

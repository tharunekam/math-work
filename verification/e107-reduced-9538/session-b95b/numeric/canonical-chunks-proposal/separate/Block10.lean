import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b10 : K 18050 3840 100 47 (Q 10) := certify (by decide +kernel)
#print axioms b10
end OMA.E107CompactProof

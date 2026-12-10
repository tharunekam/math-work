import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b45 : K 26845 9534 0 0 (F 13) := certify (by decide +kernel)
#print axioms b45
end OMA.E107CompactProof

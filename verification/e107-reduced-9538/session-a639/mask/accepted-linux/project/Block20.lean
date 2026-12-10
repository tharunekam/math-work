import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b20 : K 21430 6032 420 333 (C 4) := certify (by decide +kernel)
#print axioms b20
end OMA.E107CompactProof

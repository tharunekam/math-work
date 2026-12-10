import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b34 : K 24700 8040 660 434 (F 2) := certify (by decide +kernel)
#print axioms b34
end OMA.E107CompactProof

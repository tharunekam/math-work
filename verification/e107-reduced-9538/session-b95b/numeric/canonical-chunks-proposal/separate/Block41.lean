import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b41 : K 26800 9498 30 27 (F 9) := certify (by decide +kernel)
#print axioms b41
end OMA.E107CompactProof

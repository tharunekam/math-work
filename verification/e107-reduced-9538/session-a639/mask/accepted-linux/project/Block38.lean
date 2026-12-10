import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b38 : K 26467 9317 168 83 (F 6) := certify (by decide +kernel)
#print axioms b38
end OMA.E107CompactProof

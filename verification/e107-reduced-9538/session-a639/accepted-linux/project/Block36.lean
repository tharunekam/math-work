import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b36 : K 25855 8878 360 277 (F 4) := certify (by decide +kernel)
#print axioms b36
end OMA.E107CompactProof

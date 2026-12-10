import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b22 : K 22162 6612 224 167 (C 6) := certify (by decide +kernel)
#print axioms b22
end OMA.E107CompactProof

import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b21 : K 21850 6365 312 247 (C 5) := certify (by decide +kernel)
#print axioms b21
end OMA.E107CompactProof

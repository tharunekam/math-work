import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b26 : K 22700 6984 32 21 (C 10) := certify (by decide +kernel)
#print axioms b26
end OMA.E107CompactProof

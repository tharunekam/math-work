import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b27 : K 22732 7005 14 5 (C 11) := certify (by decide +kernel)
#print axioms b27
end OMA.E107CompactProof

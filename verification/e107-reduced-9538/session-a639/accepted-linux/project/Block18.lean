import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b18 : K 20176 5085 704 502 (C 2) := certify (by decide +kernel)
#print axioms b18
end OMA.E107CompactProof

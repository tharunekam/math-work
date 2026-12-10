import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b42 : K 26830 9525 12 9 (F 10) := certify (by decide +kernel)
#print axioms b42
end OMA.E107CompactProof

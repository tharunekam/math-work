import ChunkCore
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem b37 : K 26215 9155 252 162 (F 5) := certify (by decide +kernel)
#print axioms b37
end OMA.E107CompactProof

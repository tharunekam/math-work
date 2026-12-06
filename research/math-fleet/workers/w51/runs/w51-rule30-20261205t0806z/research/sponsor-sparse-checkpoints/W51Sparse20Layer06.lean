import W51Sparse20Layer05

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b6_0 : W51.SponsorSparseChunks.children 20 5
    [278,342,598,550,806]=[278,342,1622,1574,806] := by decide +kernel

theorem level6 : W51.SponsorSparseFast.frontier 20 6=[278,342,1622,1574,806] :=
  W51.SponsorSparseChunks.advance 20 5 level5 b6_0

#print axioms level6
end W51.SparseBlocks20

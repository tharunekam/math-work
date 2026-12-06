import W51Sparse20Layer04

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b5_0 : W51.SponsorSparseChunks.children 20 4
    [22,86,38]=[278,342,598,550,806] := by decide +kernel

theorem level5 : W51.SponsorSparseFast.frontier 20 5=[278,342,598,550,806] :=
  W51.SponsorSparseChunks.advance 20 4 level4 b5_0

#print axioms level5
end W51.SparseBlocks20

import W51Sparse20Layer01

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b2_0 : W51.SponsorSparseChunks.children 20 1
    [2]=[6] := by decide +kernel

theorem level2 : W51.SponsorSparseFast.frontier 20 2=[6] :=
  W51.SponsorSparseChunks.advance 20 1 level1 b2_0

#print axioms level2
end W51.SparseBlocks20
